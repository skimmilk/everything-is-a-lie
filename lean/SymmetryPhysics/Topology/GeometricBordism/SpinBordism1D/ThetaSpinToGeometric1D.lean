/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinPrincipalDoubleCover
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalThetaWitnesses

/-!
# Normal `Spin` Structures to 1-Dimensional Geometric Spin Manifolds

Constructs the geometric 1-dimensional orientation (`thetaToOriented1`) and spin double cover
(`thetaToSpinStructure1`) from any `ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit`,
via the unique positive unit tangent `posUnitTangent1 s x ∈ T_x M ⊆ ℝ^{1+k}` satisfying
`det [t_x | F'] = 1`. Also defines the general-`k` Lie-framed circle `s1LieSpinThetaManifoldK`
and proves (`thetaToSpin1_s1Lie_iso`) that its orientation matches `orientedSmoothSphere1.reverse`
and its 1D spin cover is isomorphic to `lieSpinCircle`.
-/

noncomputable section

open Matrix Set Metric Topology Manifold ContDiff CliffordAlgebra
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Positive Unit Tangent Vector Extraction -/

/-- Chart tangent vector `D(e ∘ c⁻¹)(c x)(e₀) ∈ ℝ^{1+k}` for a 1D chart `c`. -/
def chartTan1 {k : ℕ} {M : Type} [TopologicalSpace M] (e : M → EuclideanSpace ℝ (Fin (1 + k)))
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))) (x : M) : EuclideanSpace ℝ (Fin (1 + k)) :=
  fderiv ℝ (e ∘ c.symm) (c x) (EuclideanSpace.single 0 1)

private lemma chartTan1_mem_and_ne {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (1 + k))} (he : ContMDiff (𝓡 1) (𝓡 (1 + k)) ∞ e)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 (1 + k)) e x))
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) {x : M} (hx : x ∈ c.source) :
    chartTan1 e c x ∈ tangentSubspace 1 e x ∧ chartTan1 e c x ≠ 0 := by
  have hmd_s : MDifferentiableAt (𝓡 1) (𝓡 1) c.symm (c x) := ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 1) (𝓡 1) c x := ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (c x) ((he (c.symm (c x))).mdifferentiableAt (by simp)) hmd_s; rw [mfderiv_eq_fderiv] at hcomp
  refine ⟨?_, fun h0 => ?_⟩
  · have hsub : ∀ {y : M}, y = x → ∀ w : TangentSpace (𝓡 1) y, mfderiv (𝓡 1) (𝓡 (1 + k)) e y w ∈ tangentSubspace 1 e x := by rintro _ rfl w; exact ⟨w, rfl⟩
    change fderiv ℝ (e ∘ c.symm) (c x) (EuclideanSpace.single 0 1) ∈ tangentSubspace 1 e x; rw [hcomp]; exact hsub (c.left_inv hx) _
  · have h2 : mfderiv (𝓡 1) (𝓡 1) c.symm (c x) (EuclideanSpace.single 0 1) = 0 :=
      himm (c.symm (c x)) ((congrArg (fun f => f (EuclideanSpace.single 0 1)) hcomp).symm.trans h0 |>.trans (map_zero _).symm)
    have hcid := mfderiv_comp (c x) (by rw [c.left_inv hx]; exact hmd_c) hmd_s
    rw [(by filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy; exact c.right_inv hy : (c ∘ c.symm) =ᶠ[𝓝 (c x)] id).mfderiv_eq, mfderiv_id] at hcid
    have h3 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
      have := congrArg (fun f => f (EuclideanSpace.single 0 1)) hcid
      change EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = mfderiv (𝓡 1) (𝓡 1) c (c.symm (c x)) (mfderiv (𝓡 1) (𝓡 1) c.symm (c x) (EuclideanSpace.single 0 1)) at this
      rw [h2, map_zero] at this; exact this
    have h0' : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h3
    rw [PiLp.single_apply, if_pos rfl] at h0'; norm_num at h0'

/-- Positive unit tangent vector `posUnitTangent1 s x ∈ T_x M ⊆ ℝ^{1+k}` characterized by
`det (frameMat1 t F') = 1` for every representative `(F, u)` of `s.lift.lift x`. -/
def posUnitTangent1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) (x : s.M) : EuclideanSpace ℝ (Fin (1 + k)) :=
  let v := chartTan1 s.e (chartAt (EuclideanSpace ℝ (Fin 1)) x) x
  let u := ‖v‖⁻¹ • v
  let F' := unpadStiefel hN (Quotient.exists_rep (s.lift.lift x)).choose.frame fun _ hi a =>
    stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift (Quotient.exists_rep (s.lift.lift x)).choose_spec) hi a
  if 0 < (frameMat1 u F').det then u else -u

lemma posUnitTangent1_spec {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) (x : s.M) :
    posUnitTangent1 s x ∈ tangentSubspace 1 s.e x ∧ ‖posUnitTangent1 s x‖ = 1 ∧
    ∀ (p : SpinPrincipal k N m) (hp : Quotient.mk _ p = s.lift.lift x),
      (frameMat1 (posUnitTangent1 s x) (unpadStiefel hN p.frame fun _ hi a =>
        stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift hp) hi a)).det = 1 := by
  have ⟨hv_mem, hv_ne⟩ := chartTan1_mem_and_ne s.e_smooth s.e_imm (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) (mem_chart_source _ x)
  let u := ‖chartTan1 s.e (chartAt (EuclideanSpace ℝ (Fin 1)) x) x‖⁻¹ • chartTan1 s.e (chartAt (EuclideanSpace ℝ (Fin 1)) x) x
  have hu_mem : u ∈ tangentSubspace 1 s.e x := Submodule.smul_mem _ _ hv_mem
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  let p₀ := (Quotient.exists_rep (s.lift.lift x)).choose; let hp₀ := (Quotient.exists_rep (s.lift.lift x)).choose_spec
  let F₀ := unpadStiefel hN p₀.frame fun _ hi a =>
    stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift hp₀) hi a
  have hdet_sq : ((frameMat1 u F₀).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp
      (frameMat1_orth (F := F₀) hu_norm fun a => by
        rw [stiefelCol_unpadStiefel]; exact stiefel_orth_tangent_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift hp₀) hu_mem a))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (frameMat1 u F₀).det]
  have hdet_pos : (frameMat1 (posUnitTangent1 s x) F₀).det = 1 := by
    change (frameMat1 (if 0 < (frameMat1 u F₀).det then u else -u) F₀).det = 1
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
    · rw [if_pos (by linarith)]; exact h1
    · rw [if_neg (by linarith), frameMat1_neg_det, hm1, neg_neg]
  refine ⟨by change (if 0 < (frameMat1 u F₀).det then u else -u) ∈ _; split_ifs; exact hu_mem; exact Submodule.neg_mem _ hu_mem,
    by change ‖if 0 < (frameMat1 u F₀).det then u else -u‖ = 1; split_ifs; exact hu_norm; rw [norm_neg]; exact hu_norm, fun p hp => ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact (hp₀.trans hp.symm)
  have hg' : g • p = p₀ := hg
  have hp_eq : g⁻¹ • p₀ = p := by rw [← hg', inv_smul_smul]
  rw [show unpadStiefel hN p.frame (fun _ hi a => stiefel_tail_zero_of_normalGaussMap s.e_imm hN
      (spinLift_stiefelToGr s.lift hp) hi a) = ((soToOrthogonal k) (spinToSO k g⁻¹)) • F₀ from
    Subtype.ext (by ext r a; exact (congrArg (fun q : SpinPrincipal k N m => q.frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a) hp_eq).symm),
    frameMat1_det_smul, hdet_pos]

private lemma tangent1_collinear {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] {e : M → EuclideanSpace ℝ (Fin (1 + k))} {x : M}
    {v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k))} (hv₁ : v₁ ∈ tangentSubspace 1 e x)
    (hv₂ : v₂ ∈ tangentSubspace 1 e x) (h2 : v₂ ≠ 0) : ∃ α : ℝ, v₁ = α • v₂ := by
  rcases hv₁ with ⟨w₁, rfl⟩; rcases hv₂ with ⟨w₂, rfl⟩
  let u₁ : EuclideanSpace ℝ (Fin 1) := w₁; let u₂ : EuclideanSpace ℝ (Fin 1) := w₂
  have hu₂_ne : u₂ 0 ≠ 0 := fun h0 => h2 ((congrArg (mfderiv (𝓡 1) (𝓡 (1 + k)) e x)
    (show w₂ = 0 by change u₂ = 0; ext i; rw [Subsingleton.elim i 0]; exact h0)).trans (map_zero _))
  exact ⟨u₁ 0 / u₂ 0, (congrArg (mfderiv (𝓡 1) (𝓡 (1 + k)) e x) (show w₁ = (u₁ 0 / u₂ 0) • w₂ by
    change u₁ = (u₁ 0 / u₂ 0) • u₂; ext i; rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ hu₂_ne])).trans (map_smul _ _ _)⟩

lemma posUnitTangent1_unique {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) {x : s.M}
    {t : EuclideanSpace ℝ (Fin (1 + k))} (ht_mem : t ∈ tangentSubspace 1 s.e x) (ht_norm : ‖t‖ = 1)
    {p : SpinPrincipal k N m} (hp : Quotient.mk _ p = s.lift.lift x)
    (hdet : 0 < (frameMat1 t (unpadStiefel hN p.frame fun _ hi a =>
      stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift hp) hi a)).det) :
    t = posUnitTangent1 s x := by
  have ⟨hpos_mem, hpos_norm, hpos_det⟩ := posUnitTangent1_spec s x
  obtain ⟨α, hcol⟩ := tangent1_collinear ht_mem hpos_mem (norm_ne_zero_iff.mp (by linarith))
  have habs : |α| = 1 := by
    have := congrArg norm hcol; rw [ht_norm, norm_smul, Real.norm_eq_abs, hpos_norm, mul_one] at this; exact this.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
  · rw [hcol, one_smul]
  · exfalso; rw [hcol, neg_one_smul, frameMat1_neg_det, hpos_det p hp] at hdet; linarith

private lemma continuous_spinPrincipal_entry {k N m : ℕ} (i : Fin N) (a : Fin k) :
    Continuous (fun p : SpinPrincipal k N m => p.frame.1 i a) :=
  (continuous_apply a).comp ((continuous_apply i).comp
    ((continuous_subtype_val (p := fun M : Matrix (Fin N) (Fin k) ℝ => Mᵀ * M = 1)).comp
      ((continuous_fst (X := Stiefel k N) (Y := RealSpinorSphere k (m + 1))).comp
        principalTotalHomeoProd.continuous)))

lemma continuous_posUnitTangent1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) : Continuous (posUnitTangent1 s) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let c := chartAt (EuclideanSpace ℝ (Fin 1)) x₀
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ s.M := IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀)
  have hcd : ContDiffOn ℝ ∞ (s.e ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (s.e_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc_max))
  have hv_cont : ContinuousOn (chartTan1 s.e c) c.source :=
    ((hcd.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp c.continuousOn_toFun fun _ hx => c.map_source hx).clm_apply continuousOn_const
  let u : s.M → EuclideanSpace ℝ (Fin (1 + k)) := fun x => ‖chartTan1 s.e c x‖⁻¹ • chartTan1 s.e c x
  have hu_cont : ContinuousOn u c.source :=
    (hv_cont.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (chartTan1_mem_and_ne s.e_smooth s.e_imm hc_max hx).2).smul hv_cont
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (s.lift.lift x₀)
  obtain ⟨U_B, σ_B, hU_Bo, hb₀, hσ_Bc, _, hσ_Bs⟩ := exists_local_section_spinPrincipal k N m p₀; rw [hp₀] at hb₀
  let W : Set s.M := c.source ∩ s.lift.lift ⁻¹' U_B
  have hWo : IsOpen W := c.open_source.inter (hU_Bo.preimage s.lift.lift.continuous); have hx₀W : x₀ ∈ W := ⟨mem_chart_source _ x₀, hb₀⟩
  let matFun : s.M → Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ := fun x r j =>
    Fin.addCases (motive := fun _ => ℝ) (fun _ => u x r) (fun a => (σ_B (s.lift.lift x)).frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a) j
  have hmat_cont : ContinuousOn (fun x => (matFun x).det) W :=
    continuous_id.matrix_det.comp_continuousOn <| continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun j =>
      Fin.addCases (fun _ => ((EuclideanSpace.proj r).continuous.comp_continuousOn (hu_cont.mono inter_subset_left)).congr fun _ _ => by simp [Fin.castAdd])
        (fun a => ((continuous_spinPrincipal_entry ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a).comp_continuousOn
          (hσ_Bc.comp s.lift.lift.continuous.continuousOn fun _ hx => hx.2)).congr fun _ _ => by simp [Fin.natAdd]) j
  have hu_mem : ∀ x ∈ W, u x ∈ tangentSubspace 1 s.e x := fun x hx => Submodule.smul_mem _ _ (chartTan1_mem_and_ne s.e_smooth s.e_imm hc_max hx.1).1
  have hu_norm : ∀ x ∈ W, ‖u x‖ = 1 := fun x hx => by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chartTan1_mem_and_ne s.e_smooth s.e_imm hc_max hx.1).2)]
  have hdet_ne : (matFun x₀).det ≠ 0 := by
    let F₀ := unpadStiefel hN (σ_B (s.lift.lift x₀)).frame fun _ hi a =>
      stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift (hσ_Bs _ hb₀)) hi a
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp (frameMat1_orth (F := F₀) (hu_norm x₀ hx₀W) fun a => by
      rw [stiefelCol_unpadStiefel]; exact stiefel_orth_tangent_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift (hσ_Bs _ hb₀)) (hu_mem x₀ hx₀W) a))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    intro h0; change (frameMat1 (u x₀) F₀).det = 0 at h0; rw [h0, zero_mul] at h; norm_num at h
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · exact (continuous_neg.continuousAt.comp (hu_cont.continuousAt (c.open_source.mem_nhds (mem_chart_source _ x₀)))).congr <| by
      filter_upwards [(hmat_cont.isOpen_inter_preimage hWo isOpen_Iio).mem_nhds ⟨hx₀W, hneg⟩] with x ⟨hxW, hdet⟩
      exact posUnitTangent1_unique s (Submodule.neg_mem _ (hu_mem x hxW)) (by change ‖-(u x)‖ = 1; rw [norm_neg]; exact hu_norm x hxW)
        (hσ_Bs _ hxW.2) (by change 0 < (frameMat1 (-(u x)) _).det; rw [frameMat1_neg_det]; exact neg_pos.mpr hdet)
  · exact (hu_cont.continuousAt (c.open_source.mem_nhds (mem_chart_source _ x₀))).congr <| by
      filter_upwards [(hmat_cont.isOpen_inter_preimage hWo isOpen_Ioi).mem_nhds ⟨hx₀W, hpos⟩] with x ⟨hxW, hdet⟩
      exact posUnitTangent1_unique s (hu_mem x hxW) (hu_norm x hxW) (hσ_Bs _ hxW.2) hdet

/-! ### 2. Induced 1D Orientation and Spin Double Cover -/

private lemma chartTan1_negChart {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (1 + k))} (he : ContMDiff (𝓡 1) (𝓡 (1 + k)) ∞ e)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))} (hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M)
    {y : M} (hy : y ∈ c.source) :
    chartTan1 e (OrientedSmoothManifold1.negChart c) y = -(chartTan1 e c y) := by
  have hcd : ContDiffOn ℝ ∞ (e ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
  have hdiff : HasFDerivAt (e ∘ c.symm) (fderiv ℝ (e ∘ c.symm) (c y)) (-(-(c y))) := by
    simpa only [neg_neg] using ((hcd.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => e (c.symm (-z)))
      ((fderiv ℝ (e ∘ c.symm) (c y)).comp (-(ContinuousLinearMap.id ℝ _))) (-(c y)) :=
    hdiff.comp (-(c y)) (hasFDerivAt_id (-(c y))).neg
  unfold chartTan1; change fderiv ℝ (fun z => e (c.symm (-z))) (-(c y)) (EuclideanSpace.single 0 1) = _
  rw [hcomp.fderiv]; simp

/-- Oriented smooth 1-manifold induced by a normal `Spin` structure on `s.M ↪ ℝ^{1+k}`. -/
abbrev thetaToOriented1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) : OrientedSmoothManifold1.{0} where
  M := s.M
  orientAtlas := {c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ s.M |
    ∀ x ∈ c.source, 0 < ⟪posUnitTangent1 s x, chartTan1 s.e c x⟫}
  orientAtlas_subset _ hc := hc.1
  orientAtlas_cover x := by
    let c := chartAt (EuclideanSpace ℝ (Fin 1)) x
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ s.M := IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)
    have hcd : ContDiffOn ℝ ∞ (s.e ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.mp (s.e_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc_max))
    have hf_cont : ContinuousOn (fun y => ⟪posUnitTangent1 s y, chartTan1 s.e c y⟫) c.source :=
      (continuous_posUnitTangent1 s).continuousOn.inner <|
        ((hcd.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp c.continuousOn_toFun fun _ hy => c.map_source hy).clm_apply continuousOn_const
    have hx_ne : ⟪posUnitTangent1 s x, chartTan1 s.e c x⟫ ≠ 0 := by
      have ⟨hv_mem, hv_ne⟩ := chartTan1_mem_and_ne s.e_smooth s.e_imm hc_max (mem_chart_source _ x)
      have ⟨hpos_mem, hpos_norm, _⟩ := posUnitTangent1_spec s x
      obtain ⟨α, hcol⟩ := tangent1_collinear hv_mem hpos_mem (norm_ne_zero_iff.mp (by linarith))
      have hα : α ≠ 0 := fun h0 => hv_ne (by rw [hcol, h0, zero_smul])
      rw [hcol, inner_smul_right, real_inner_self_eq_norm_sq, hpos_norm]; simp [hα]
    rcases lt_or_gt_of_ne hx_ne with hneg | hpos
    · let U := c.source ∩ {y | ⟪posUnitTangent1 s y, chartTan1 s.e c y⟫ < 0}
      have hcU : c.restrOpen U (hf_cont.isOpen_inter_preimage c.open_source isOpen_Iio) ∈ IsManifold.maximalAtlas (𝓡 1) ∞ s.M :=
        OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ((contMDiffOn_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
          ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
      refine ⟨OrientedSmoothManifold1.negChart (c.restrOpen U (hf_cont.isOpen_inter_preimage c.open_source isOpen_Iio)),
        ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
          (contDiff_neg.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hcU))
          ((contMDiffOn_symm_of_mem_maximalAtlas hcU).comp contDiff_neg.contMDiff.contMDiffOn fun _ hy => hy), fun y hy => ?_⟩,
          ⟨mem_chart_source _ x, ⟨mem_chart_source _ x, hneg⟩⟩⟩
      rw [chartTan1_negChart s.e_smooth hcU hy, inner_neg_right, neg_pos]; exact hy.2.2
    · exact ⟨c.restrOpen (c.source ∩ {y | 0 < ⟪posUnitTangent1 s y, chartTan1 s.e c y⟫})
        (hf_cont.isOpen_inter_preimage c.open_source isOpen_Ioi), ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        ((contMDiffOn_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
        ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1), fun _ hy => hy.2.2⟩,
        ⟨mem_chart_source _ x, ⟨mem_chart_source _ x, hpos⟩⟩⟩
  orientAtlas_pos c₁ hc₁ c₂ hc₂ y hy := by
    let x := c₁.symm y
    have hτ_diff : HasFDerivAt (c₁.symm.trans c₂) (fderiv ℝ (c₁.symm.trans c₂) y) y :=
      (((by simpa [ModelWithCorners.extendCoordChange] using (𝓡 1).contDiffOn_extendCoordChange hc₁.1 hc₂.1 :
        ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source).contDiffAt
          ((c₁.symm.trans c₂).open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have he₂_diff : HasFDerivAt (s.e ∘ c₂.symm) (fderiv ℝ (s.e ∘ c₂.symm) (c₂ x)) (c₂ x) :=
      (((contMDiffOn_iff_contDiffOn.mp (s.e_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc₂.1))).contDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hy.2))).differentiableAt (by simp)).hasFDerivAt
    have hfd : fderiv ℝ (s.e ∘ c₁.symm) y = (fderiv ℝ (s.e ∘ c₂.symm) (c₂ x)).comp (fderiv ℝ (c₁.symm.trans c₂) y) :=
      ((he₂_diff.comp y hτ_diff).congr_of_eventuallyEq (by
        filter_upwards [(c₁.symm.trans c₂).open_source.mem_nhds hy] with z hz
        have hz2 : c₁.symm z ∈ c₂.source := hz.2
        change s.e (c₁.symm z) = s.e (c₂.symm (c₂ (c₁.symm z))); rw [c₂.left_inv hz2])).fderiv
    have hch : chartTan1 s.e c₁ x = deriv1 (c₁.symm.trans c₂) y • chartTan1 s.e c₂ x := by
      unfold chartTan1; rw [c₁.right_inv hy.1, hfd, ContinuousLinearMap.comp_apply,
        show fderiv ℝ (c₁.symm.trans c₂) y (EuclideanSpace.single 0 1) = deriv1 (c₁.symm.trans c₂) y • EuclideanSpace.single 0 1 by
          ext i; rw [Subsingleton.elim i 0]; simp [deriv1], map_smul]
    have hpos1 := hc₁.2 x (c₁.map_target hy.1); rw [hch, inner_smul_right] at hpos1
    exact pos_of_mul_pos_left hpos1 (hc₂.2 x hy.2).le

/-- Frame map `SpinLiftFiber s.lift.lift → SO(1 + k)` sending `(x, p) ↦ [posUnitTangent1 s x | F']`. -/
def thetaFrameMap1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) :
    C(SpinLiftFiber s.lift.lift, Matrix.specialOrthogonalGroup (Fin (1 + k)) ℝ) where
  toFun xp :=
    let F' := unpadStiefel hN xp.1.2.frame fun _ hi a =>
      stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift xp.2) hi a
    ⟨frameMat1 (posUnitTangent1 s xp.1.1) F',
      frameMat1_orth (posUnitTangent1_spec s xp.1.1).2.1 fun a => by
        rw [stiefelCol_unpadStiefel]; exact stiefel_orth_tangent_of_normalGaussMap s.e_imm hN
          (spinLift_stiefelToGr s.lift xp.2) (posUnitTangent1_spec s xp.1.1).1 a,
      (posUnitTangent1_spec s xp.1.1).2.2 xp.1.2 xp.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun r => continuous_pi fun j =>
    Fin.addCases (fun i => ((EuclideanSpace.proj r).continuous.comp ((continuous_posUnitTangent1 s).comp
        (continuous_fst.comp continuous_subtype_val))).congr fun xp => (frameMat1_castAdd _ _ r i).symm)
      (fun a => ((continuous_spinPrincipal_entry ⟨r.1, lt_of_lt_of_le r.2 hN⟩ a).comp
        (continuous_snd.comp continuous_subtype_val)).congr fun xp => by rw [frameMat1_natAdd]; rfl) j) _

lemma thetaFrameMap1_equiv {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) (xp : SpinLiftFiber s.lift.lift) (g : SpinGroup k) :
    thetaFrameMap1 s ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
      thetaFrameMap1 s xp * (spinToSO (1 + k) (spinEmbed (finNatAdd1Emb k) g))⁻¹ :=
  Subtype.ext (by
    rw [← map_inv (spinToSO (1 + k))]
    change frameMat1 (posUnitTangent1 s xp.1.1) _ = frameMat1 (posUnitTangent1 s xp.1.1) _ * _
    rw [show unpadStiefel hN (g • xp.1.2).frame _ = ((soToOrthogonal k) (spinToSO k g)) • unpadStiefel hN xp.1.2.frame _ from Subtype.ext rfl]
    exact frameMat1_mul_spinEmbed_inv (posUnitTangent1 s xp.1.1) _ g)

/-- 1D spin structure (`SmoothDoubleCover (𝓡 1) s.M`) induced by a normal `Spin` structure on `s`. -/
def thetaToSpinStructure1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) :
    SpinStructure1.{0} (thetaToOriented1 s).M :=
  spinDoubleCoverOfEquivFrame (𝓡 1) (finNatAdd1Emb k) s.lift.lift (thetaFrameMap1 s) (thetaFrameMap1_equiv s)

/-! ### 3. General-`k` Lie-Framed Circle `s1LieSpinThetaManifoldK` and Polynomial Global Section -/

private lemma exists_angle_smoothSphere1 (x : SmoothSphere 1) : ∃ θ : ℝ, x.1 0 = Real.cos θ ∧ x.1 1 = Real.sin θ := by
  have hsq := sphere1_sq_sum x; have hx : x.1 0 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  let θ := if 0 ≤ x.1 1 then Real.arccos (x.1 0) else -Real.arccos (x.1 0)
  refine ⟨θ, by dsimp [θ]; split_ifs <;> simp [Real.cos_arccos hx.1 hx.2], ?_⟩
  dsimp [θ]; split_ifs with hy
  · rw [Real.sin_arccos, show 1 - (x.1 0) ^ 2 = (x.1 1) ^ 2 by linarith, Real.sqrt_sq hy]
  · rw [Real.sin_neg, Real.sin_arccos, show 1 - (x.1 0) ^ 2 = (x.1 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hy), neg_neg]

private def rotK (k : ℕ) (hk : 2 ≤ k) (x : SmoothSphere 1) : Matrix.orthogonalGroup (Fin k) ℝ :=
  soToOrthogonal k ⟨Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then x.1 0 else if i.1 = 0 ∧ j.1 = 1 then -(x.1 1)
    else if i.1 = 1 ∧ j.1 = 0 then x.1 1 else if i.1 = 1 ∧ j.1 = 1 then x.1 0 else if i = j then 1 else 0, by
      obtain ⟨θ, hx0, hx1⟩ := exists_angle_smoothSphere1 x
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
      rw [show (Matrix.of fun i j : Fin k => if i.1 = 0 ∧ j.1 = 0 then x.1 0 else if i.1 = 0 ∧ j.1 = 1 then -(x.1 1)
          else if i.1 = 1 ∧ j.1 = 0 then x.1 1 else if i.1 = 1 ∧ j.1 = 1 then x.1 0 else if i = j then 1 else 0) =
          (planarRot (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ h01 θ).1 from by
        ext i j; simp only [Matrix.of_apply, planarRot, planarRotMat, hx0, hx1]
        by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hi1 : i = ⟨1, by omega⟩ <;>
          by_cases hj0 : j = ⟨0, by omega⟩ <;> by_cases hj1 : j = ⟨1, by omega⟩
        all_goals simp_all [Fin.ext_iff]]
      exact (planarRot (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ h01 θ).2⟩

private lemma continuous_rotK (k : ℕ) (hk : 2 ≤ k) : Continuous (rotK k hk) :=
  (continuous_soToOrthogonal k).comp <| Continuous.subtype_mk (continuous_matrix fun i j => by
    change Continuous (fun x : SmoothSphere 1 => if i.1 = 0 ∧ j.1 = 0 then x.1 0 else if i.1 = 0 ∧ j.1 = 1 then -(x.1 1)
      else if i.1 = 1 ∧ j.1 = 0 then x.1 1 else if i.1 = 1 ∧ j.1 = 1 then x.1 0 else if i = j then 1 else 0)
    have hx0 : Continuous (fun x : SmoothSphere 1 => x.1 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hx1 : Continuous (fun x : SmoothSphere 1 => x.1 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    split_ifs <;> first | exact hx0 | exact hx1 | exact hx1.neg | exact continuous_const) _

/-- Standard unit spinor with `1` in coordinate `(0, ∅)` and `0` elsewhere. -/
private def stdSpinor (k m : ℕ) : RealSpinorSphere k (m + 1) :=
  ⟨WithLp.toLp 2 (fun p => if p = (⟨0, Nat.succ_pos m⟩, (∅ : Finset (Fin k))) then (1 : ℝ) else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
      Finset.sum_eq_single (⟨0, Nat.succ_pos m⟩, (∅ : Finset (Fin k)))] <;> simp⟩

/-- Lie-framed (twisted) `Spin` structure on `S¹` for arbitrary `k ≥ 2`, `1 + k ≤ N`, `m : ℕ`. -/
def s1LieSpinThetaManifoldK (k N m : ℕ) (hk : 2 ≤ k) (hN : 1 + k ≤ N) :
    ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit where
  M := SmoothSphere 1; e := s1Embed k (by omega)
  e_smooth := contMDiff_s1Embed k (by omega); e_inj := injective_s1Embed k (by omega); e_imm := s1Embed_imm k (by omega)
  lift :=
    ⟨⟨fun x => Quotient.mk _ ⟨padStiefel hN (rotK k hk x • s1NormalFrame k (by omega) x), stdSpinor k m⟩,
      continuous_quotient_mk'.comp <| principalTotalHomeoProd.symm.continuous.comp <|
        ((continuous_padStiefel hN).comp (continuous_smul.comp ((continuous_rotK k hk).prodMk
          (s1NormalFrame k (by omega)).continuous))).prodMk continuous_const⟩,
      fun x => by
        change stiefelToGr (padStiefel hN (rotK k hk x • s1NormalFrame k (by omega) x)) = _
        rw [padStiefel_smul, stiefelToGr_smul]; exact s1NormalFrame_toGr (by omega) hN x⟩
  f := ContinuousMap.const _ PUnit.unit

private lemma s1_stereo_tCW_neg {k : ℕ} (hk : 1 ≤ k) {c : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (hc : c ∈ orientedSmoothSphere1.orientAtlas) {z : SmoothSphere 1} (hz : z ∈ c.source) :
    ⟪padVec (by omega : 2 ≤ 1 + k) (WithLp.toLp 2 ![z.1 1, -(z.1 0)]), chartTan1 (s1Embed k hk) c z⟫ < 0 := by
  let tCW : SmoothSphere 1 → EuclideanSpace ℝ (Fin (1 + k)) := fun x => padVec (by omega : 2 ≤ 1 + k) (WithLp.toLp 2 ![x.1 1, -(x.1 0)])
  have hst0 : ∀ t : EuclideanSpace ℝ (Fin 1), ⟪tCW (s1StereoChart0.symm t), chartTan1 (s1Embed k hk) s1StereoChart0 (s1StereoChart0.symm t)⟫ < 0 := fun t => by
    have hd : (0 : ℝ) < 1 + (t 0) ^ 2 := by positivity
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let L2 : Fin 2 → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      Fin.cases ((-(4 * t 0) / (1 + (t 0) ^ 2) ^ 2) • p0) (fun _ => (2 * (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ^ 2) • p0)
    have hf0 : HasDerivAt (fun r : ℝ => (1 - r ^ 2) / (1 + r ^ 2)) (-(4 * t 0) / (1 + (t 0) ^ 2) ^ 2) (t 0) :=
      (((hasDerivAt_const (t 0) (1 : ℝ)).fun_sub ((hasDerivAt_id (t 0)).pow 2)).fun_div
        ((hasDerivAt_const (t 0) (1 : ℝ)).fun_add ((hasDerivAt_id (t 0)).pow 2)) hd.ne').congr_deriv (by simp; ring)
    have hf1 : HasDerivAt (fun r : ℝ => 2 * r / (1 + r ^ 2)) (2 * (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ^ 2) (t 0) :=
      (((hasDerivAt_id (t 0)).const_mul 2).fun_div
        ((hasDerivAt_const (t 0) (1 : ℝ)).fun_add ((hasDerivAt_id (t 0)).pow 2)) hd.ne').congr_deriv (by simp; ring)
    have hF2 : HasFDerivAt (fun (u : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) =>
        Fin.cases ((1 - (u 0) ^ 2) / (1 + (u 0) ^ 2)) (fun _ => 2 * u 0 / (1 + (u 0) ^ 2)) i) (ContinuousLinearMap.pi L2) t :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hf0.comp_hasFDerivAt t p0.hasFDerivAt; exact hf1.comp_hasFDerivAt t p0.hasFDerivAt
    have hcomp_fd : HasFDerivAt (s1Embed k hk ∘ s1StereoChart0.symm)
        ((padVec (by omega : 2 ≤ 1 + k)).comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi L2))) t :=
      ((padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.comp t
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp t hF2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => congrArg (padVec (by omega : 2 ≤ 1 + k)) (PiLp.ext fun i => by fin_cases i <;> rfl))
    unfold chartTan1; rw [s1StereoChart0.right_inv (mem_univ _), hcomp_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_padVec_left, projVec_padVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change L2 0 (EuclideanSpace.single 0 1) * star ((s1StereoChart0.symm t).1 1) +
      L2 1 (EuclideanSpace.single 0 1) * star (-((s1StereoChart0.symm t).1 0)) < 0
    rw [show L2 0 (EuclideanSpace.single 0 1) = -(4 * t 0) / (1 + (t 0) ^ 2) ^ 2 by simp [L2, p0],
      show L2 1 (EuclideanSpace.single 0 1) = 2 * (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ^ 2 by
        change ((2 * (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ^ 2) • p0) (EuclideanSpace.single 0 1) = _; simp [p0],
      star_trivial, star_trivial, show (s1StereoChart0.symm t).1 0 = (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) from rfl,
      show (s1StereoChart0.symm t).1 1 = 2 * t 0 / (1 + (t 0) ^ 2) from rfl,
      show (-(4 * t 0) / (1 + (t 0) ^ 2) ^ 2) * (2 * t 0 / (1 + (t 0) ^ 2)) +
        (2 * (1 - (t 0) ^ 2) / (1 + (t 0) ^ 2) ^ 2) * (-((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2))) = -(2 / (1 + (t 0) ^ 2)) by field_simp [hd.ne']; ring]
    linarith [show (0 : ℝ) < 2 / (1 + (t 0) ^ 2) by positivity]
  rcases hc with rfl | rfl
  · simpa [s1StereoChart0.left_inv hz] using hst0 (s1StereoChart0 z)
  · have hneg : chartTan1 (s1Embed k hk) s1StereoChart1 z = -(chartTan1 (s1Embed k hk) s1StereoChart0 (-z)) := by
      unfold chartTan1
      rw [show s1Embed k hk ∘ s1StereoChart1.symm = -(s1Embed k hk ∘ s1StereoChart0.symm) from
        funext fun u => map_neg (padVec (by omega : 2 ≤ 1 + k)) (s1StereoChart0.symm u).1]
      exact congrArg (fun L => L (EuclideanSpace.single 0 1)) (((contMDiffOn_iff_contDiffOn.mp ((contMDiff_s1Embed k hk).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas s1StereoChart0_mem_maximalAtlas))).contDiffAt
          (s1StereoChart0.open_target.mem_nhds (mem_univ _))).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    have ht_anti : tCW z = -(tCW (-z)) := by
      dsimp only [tCW]; rw [← map_neg (padVec (by omega : 2 ≤ 1 + k))]; congr 1; ext i; fin_cases i
      · change z.1 1 = -(-(z.1 1)); ring
      · change -(z.1 0) = -(-(-(z.1 0))); ring
    change ⟪tCW z, chartTan1 (s1Embed k hk) s1StereoChart1 z⟫ < 0; rw [hneg, ht_anti, inner_neg_neg]
    have hst := hst0 (s1StereoChart0 (-z))
    rwa [s1StereoChart0.left_inv (show -(z.1 0) ≠ -1 from fun h => hz (by linarith))] at hst

private lemma planarRot_01_mul_12_eq_frame {k : ℕ} (hk : 2 ≤ k) (x : SmoothSphere 1) (θ : ℝ)
    (hx0 : x.1 0 = Real.cos θ) (hx1 : x.1 1 = Real.sin θ) :
    let e0 : Fin (1 + k) := ⟨0, by omega⟩; let e1 : Fin (1 + k) := ⟨1, by omega⟩; let e2 : Fin (1 + k) := ⟨2, by omega⟩
    (planarRot e0 e1 (fun h => by have := congrArg Fin.val h; change 0 = 1 at this; omega) (θ - Real.pi / 2)).1 *
      (planarRot e1 e2 (fun h => by have := congrArg Fin.val h; change 1 = 2 at this; omega) (-θ)).1 =
    frameMat1 (padVec (by omega : 2 ≤ 1 + k) (WithLp.toLp 2 ![x.1 1, -(x.1 0)]))
      (rotK k hk x • s1NormalFrame k (by omega) x) := by
  intro e0 e1 e2
  have h01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; change 0 = 1 at this; omega
  have h12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; change 1 = 2 at this; omega
  have h02 : e0 ≠ e2 := fun h => by have := congrArg Fin.val h; change 0 = 2 at this; omega
  have hcos_sh : Real.cos (θ - Real.pi / 2) = x.1 1 := by rw [Real.cos_sub_pi_div_two, hx1]
  have hsin_sh : Real.sin (θ - Real.pi / 2) = -(x.1 0) := by rw [Real.sin_sub_pi_div_two, hx0]
  ext r c; rw [Matrix.mul_apply]
  change (∑ u : Fin (1 + k), planarRotMat e0 e1 (θ - Real.pi / 2) r u * planarRotMat e1 e2 (-θ) u c) = _
  refine Fin.addCases (fun c0 => ?_) (fun a => ?_) c
  · rw [Subsingleton.elim c0 0, frameMat1_castAdd]
    have hc0 : Fin.castAdd k (0 : Fin 1) = e0 := rfl; rw [hc0]
    rw [Finset.sum_eq_single e0 (fun u _ hu => by simp [planarRotMat, hu, h01, h02]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [planarRotMat, h01, h02, hcos_sh, hsin_sh, ↓reduceIte, mul_one, and_true, and_false]
    by_cases hr0 : r = e0
    · subst hr0; rw [if_pos rfl, padVec_apply_lt _ _ (by dsimp [e0]; omega)]; rfl
    · by_cases hr1 : r = e1
      · subst hr1; rw [if_neg h01.symm, if_pos rfl, padVec_apply_lt _ _ (by dsimp [e1]; omega)]; rfl
      · rw [if_neg hr0, if_neg hr1, if_neg hr0, padVec_apply_ge _ _ (by have := Fin.val_ne_of_ne hr0; have := Fin.val_ne_of_ne hr1; dsimp [e0, e1] at *; omega)]
  · rw [frameMat1_natAdd]; change _ = ((s1NormalFrame k (by omega) x).1 * (rotK k hk x).1ᵀ) r a; rw [Matrix.mul_apply]
    let a0 : Fin k := ⟨0, by omega⟩; let a1 : Fin k := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; simp [a0, a1] at this
    by_cases ha0 : a.1 = 0
    · rw [show Fin.natAdd 1 a = e1 from Fin.ext (by simp [e1, ha0]),
        Finset.sum_eq_add e1 e2 h12 (fun u _ hu => by simp [planarRotMat, hu.1, hu.2]) (by simp) (by simp),
        Finset.sum_eq_add a0 a1 ha01 (fun b _ hb => by
          simp [rotK, soToOrthogonal, Matrix.transpose_apply, ha0, show b.1 ≠ 0 from fun h => hb.1 (Fin.ext h),
            show b.1 ≠ 1 from fun h => hb.2 (Fin.ext h), show a ≠ b from fun h => hb.1 (Fin.ext (h ▸ ha0))]) (by simp) (by simp)]
      simp only [planarRotMat, h12, h01.symm, h12.symm, h02.symm, hcos_sh, hsin_sh, Real.cos_neg, Real.sin_neg,
        ← hx0, ← hx1, ↓reduceIte, and_true, and_false]
      change _ = (s1NormalFrame k (by omega) x).1 r a0 * (rotK k hk x).1 a a0 + (s1NormalFrame k (by omega) x).1 r a1 * (rotK k hk x).1 a a1
      rw [show (s1NormalFrame k (by omega) x).1 r a0 * (rotK k hk x).1 a a0 + (s1NormalFrame k (by omega) x).1 r a1 * (rotK k hk x).1 a a1 =
          (if hr : r.1 < 2 then x.1 ⟨r.1, hr⟩ else 0) * x.1 0 + (if r.1 = 2 then 1 else 0) * -(x.1 1) by simp [s1NormalFrame, rotK, soToOrthogonal, a0, a1, ha0]]
      by_cases hr0 : r = e0; · subst hr0; rw [if_neg h02]; simp [e0]
      by_cases hr1 : r = e1; · subst hr1; simp [h01.symm, h12, e1]
      by_cases hr2 : r = e2; · subst hr2; simp [h02.symm, h12.symm, e2]
      simp [hr0, hr1, hr2, show ¬ r.1 < 2 by have := Fin.val_ne_of_ne hr0; have := Fin.val_ne_of_ne hr1; dsimp [e0, e1] at *; omega,
        show r.1 ≠ 2 from fun h => hr2 (Fin.ext h)]
    · by_cases ha1 : a.1 = 1
      · rw [show Fin.natAdd 1 a = e2 from Fin.ext (by simp [e2, ha1]),
          Finset.sum_eq_add e1 e2 h12 (fun u _ hu => by simp [planarRotMat, hu.1, hu.2, h12.symm]) (by simp) (by simp),
          Finset.sum_eq_add a0 a1 ha01 (fun b _ hb => by
            simp [rotK, soToOrthogonal, Matrix.transpose_apply, ha1, show b.1 ≠ 0 from fun h => hb.1 (Fin.ext h),
              show b.1 ≠ 1 from fun h => hb.2 (Fin.ext h), show a ≠ b from fun h => hb.2 (Fin.ext (h ▸ ha1))]) (by simp) (by simp)]
        simp only [planarRotMat, h01.symm, h12.symm, h02.symm, hcos_sh, hsin_sh, Real.cos_neg, Real.sin_neg,
          ← hx0, ← hx1, ↓reduceIte, and_true, and_false]
        change _ = (s1NormalFrame k (by omega) x).1 r a0 * (rotK k hk x).1 a a0 + (s1NormalFrame k (by omega) x).1 r a1 * (rotK k hk x).1 a a1
        rw [show (s1NormalFrame k (by omega) x).1 r a0 * (rotK k hk x).1 a a0 + (s1NormalFrame k (by omega) x).1 r a1 * (rotK k hk x).1 a a1 =
            (if hr : r.1 < 2 then x.1 ⟨r.1, hr⟩ else 0) * x.1 1 + (if r.1 = 2 then 1 else 0) * x.1 0 by simp [s1NormalFrame, rotK, soToOrthogonal, a0, a1, ha1]]
        by_cases hr0 : r = e0; · subst hr0; rw [if_neg h02]; simp [e0]
        by_cases hr1 : r = e1; · subst hr1; simp [h01.symm, h12, e1]
        by_cases hr2 : r = e2; · subst hr2; simp [h02.symm, h12.symm, e2]
        simp [hr0, hr1, hr2, show ¬ r.1 < 2 by have := Fin.val_ne_of_ne hr0; have := Fin.val_ne_of_ne hr1; dsimp [e0, e1] at *; omega,
          show r.1 ≠ 2 from fun h => hr2 (Fin.ext h)]
      · have hne0 : Fin.natAdd 1 a ≠ e0 := fun h => by have := congrArg Fin.val h; simp [e0] at this
        have hne1 : Fin.natAdd 1 a ≠ e1 := fun h => ha0 (by have := congrArg Fin.val h; simp [e1] at this; omega)
        have hne2 : Fin.natAdd 1 a ≠ e2 := fun h => ha1 (by have := congrArg Fin.val h; simp [e2] at this; omega)
        rw [Finset.sum_eq_single (Fin.natAdd 1 a) (fun u _ hu => by simp [planarRotMat, hne1, hne2, hu]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a (fun b _ hba => by simp [rotK, soToOrthogonal, Matrix.transpose_apply, ha0, ha1, hba.symm])
            (fun h => absurd (Finset.mem_univ _) h)]
        simp only [planarRotMat, hne0, hne1, hne2, ↓reduceIte, and_false, mul_one]
        change _ = (s1NormalFrame k (by omega) x).1 r a * (rotK k hk x).1 a a
        rw [show (rotK k hk x).1 a a = 1 by simp [rotK, soToOrthogonal, ha0, ha1], mul_one]
        by_cases hra : r = Fin.natAdd 1 a
        · subst hra; simp [s1NormalFrame, ha0, add_comm]
        · simp [s1NormalFrame, ha0, hra, show r.1 ≠ a.1 + 1 from fun h => hra (Fin.ext (by simp; omega))]

/-- On `s1LieSpinThetaManifoldK`, the identity `S¹ → S¹` is orientation-preserving to
`orientedSmoothSphere1.reverse` and `thetaToSpinStructure1` is isomorphic to `lieSpinCircle`. -/
theorem thetaToSpin1_s1Lie_iso (k N m : ℕ) (hk : 2 ≤ k) (hN : 1 + k ≤ N) :
    (thetaToOriented1 (s1LieSpinThetaManifoldK k N m hk hN)).IsOrientPreserving
      (Y := orientedSmoothSphere1.reverse) (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) ∧
    Nonempty (SpinStructure1Iso (lieSpinCircle.pullback (contMDiff_id (I := 𝓡 1)))
      (thetaToSpinStructure1 (s1LieSpinThetaManifoldK k N m hk hN))) := by
  let s := s1LieSpinThetaManifoldK k N m hk hN
  let e0 : Fin (1 + k) := ⟨0, by omega⟩; let e1 : Fin (1 + k) := ⟨1, by omega⟩; let e2 : Fin (1 + k) := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e0, e1] at this
  have h12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e1, e2] at this
  let tCW : SmoothSphere 1 → EuclideanSpace ℝ (Fin (1 + k)) := fun x => padVec (by omega : 2 ≤ 1 + k) (WithLp.toLp 2 ![x.1 1, -(x.1 0)])
  let c0 := CliffordAlgebra.ι (euclidQuadForm (pinSign false) (1 + k)) (Pi.single e0 (1 : ℝ))
  let c1 := CliffordAlgebra.ι (euclidQuadForm (pinSign false) (1 + k)) (Pi.single e1 (1 : ℝ))
  let c2 := CliffordAlgebra.ι (euclidQuadForm (pinSign false) (1 + k)) (Pi.single e2 (1 : ℝ))
  let hRaw : SmoothSphere 1 → RealClifford false (1 + k) := fun x =>
    ((1 + x.1 0) / 2) • (1 : RealClifford false (1 + k)) + (x.1 1 / 2) • (c0 * c1) - (x.1 1 / 2) • (c1 * c2) + ((1 - x.1 0) / 2) • (c0 * c2)
  have hhRaw_eq : ∀ (x : SmoothSphere 1) (θ : ℝ), x.1 0 = Real.cos θ → x.1 1 = Real.sin θ →
      hRaw x = (spinPlanarRot (1 + k) e0 e1 h01 θ * spinPlanarRot (1 + k) e1 e2 h12 (-θ)).1.1 := fun x θ hx0 hx1 => by
    have hrot : ∀ (a b : Fin (1 + k)) (hab : a ≠ b) (φ : ℝ), (spinPlanarRot (1 + k) a b hab φ).1.1 =
        Real.cos (φ / 2) • (1 : RealClifford false (1 + k)) + Real.sin (φ / 2) •
          (CliffordAlgebra.ι (euclidQuadForm (pinSign false) (1 + k)) (Pi.single a 1) *
            CliffordAlgebra.ι (euclidQuadForm (pinSign false) (1 + k)) (Pi.single b 1)) := fun a b hab φ => by
      change cliffordEmbed (fin2Embed a b hab) (algebraMap ℝ _ (Complex.exp (↑(φ / 2) * Complex.I)).re +
        (Complex.exp (↑(φ / 2) * Complex.I)).im • (CliffordAlgebra.ι _ (Pi.single 0 1) * CliffordAlgebra.ι _ (Pi.single 1 1))) = _
      rw [map_add, map_smul, map_mul, Algebra.algebraMap_eq_smul_one, map_smul, map_one, cliffordEmbed_ι, cliffordEmbed_ι,
        extendByZero_single, extendByZero_single, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; rfl
    have hprod : (c0 * c1) * (c1 * c2) = -(c0 * c2) := by
      have hc1sq : c1 * c1 = -1 := by
        have h := ι_single_mul_ι_single false e1 e1; rw [if_pos rfl] at h
        exact h.trans (by change algebraMap ℝ (RealClifford false (1 + k)) (-1) = -1; rw [map_neg, map_one])
      rw [mul_assoc c0 c1, ← mul_assoc c1 c1, hc1sq, neg_one_mul, mul_neg]
    change hRaw x = (spinPlanarRot (1 + k) e0 e1 h01 θ).1.1 * (spinPlanarRot (1 + k) e1 e2 h12 (-θ)).1.1
    rw [hrot e0 e1 h01 θ, hrot e1 e2 h12 (-θ), neg_div, Real.cos_neg, Real.sin_neg]
    have hcos := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hsin := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hsin
    have hsq1 := Real.cos_sq_add_sin_sq (θ / 2); dsimp only [hRaw, c0, c1, c2] at hprod ⊢
    rw [show (1 + x.1 0) / 2 = Real.cos (θ / 2) * Real.cos (θ / 2) by rw [hx0]; linarith [sq (Real.cos (θ / 2))],
      show (1 - x.1 0) / 2 = Real.sin (θ / 2) * Real.sin (θ / 2) by rw [hx0]; linarith [sq (Real.cos (θ / 2)), sq (Real.sin (θ / 2))],
      show x.1 1 / 2 = Real.cos (θ / 2) * Real.sin (θ / 2) by rw [hx1]; linarith]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hprod, smul_neg]; module
  have hSpin_ex : ∀ x : SmoothSphere 1, ∃ g : SpinGroup (1 + k), g.1.1 = hRaw x := fun x => by
    obtain ⟨θ, hx0, hx1⟩ := exists_angle_smoothSphere1 x
    exact ⟨spinPlanarRot (1 + k) e0 e1 h01 θ * spinPlanarRot (1 + k) e1 e2 h12 (-θ), (hhRaw_eq x θ hx0 hx1).symm⟩
  let hBase : SmoothSphere 1 → SpinGroup (1 + k) := fun x =>
    ⟨⟨hRaw x, (hSpin_ex x).choose_spec ▸ (hSpin_ex x).choose.1.2⟩,
      by change involute (hRaw x) = hRaw x; rw [← (hSpin_ex x).choose_spec]; exact (hSpin_ex x).choose.2⟩
  have hhBase_cont : Continuous hBase := by
    let ev := cliffordEquivSpinor false (1 + k)
    have hx0 : Continuous (fun x : SmoothSphere 1 => x.1 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hx1 : Continuous (fun x : SmoothSphere 1 => x.1 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    have hraw_cont : Continuous hRaw := by
      rw [show hRaw = (cliffordHomeoSpinor false (1 + k)).symm ∘ fun x : SmoothSphere 1 =>
          ((1 + x.1 0) / 2) • ev 1 + (x.1 1 / 2) • ev (c0 * c1) - (x.1 1 / 2) • ev (c1 * c2) + ((1 - x.1 0) / 2) • ev (c0 * c2) from
        funext fun x => by change hRaw x = ev.symm _; simp only [map_add, map_sub, map_smul, LinearEquiv.symm_apply_apply, hRaw]]
      exact (cliffordHomeoSpinor false (1 + k)).symm.continuous.comp <|
        ((((continuous_const.add hx0).div_const 2).smul continuous_const).add ((hx1.div_const 2).smul continuous_const)).sub
          ((hx1.div_const 2).smul continuous_const) |>.add (((continuous_const.sub hx0).div_const 2).smul continuous_const)
    exact (hraw_cont.subtype_mk _).subtype_mk _
  let hSec : SmoothSphere 1 → SpinGroup (1 + k) := fun x => spinPlanarRot (1 + k) e0 e1 h01 (-(Real.pi / 2)) * hBase x
  have hhSec_so : ∀ x : SmoothSphere 1, (spinToSO (1 + k) (hSec x)).1 = frameMat1 (tCW x) (rotK k hk x • s1NormalFrame k (by omega) x) := fun x => by
    obtain ⟨θ, hx0, hx1⟩ := exists_angle_smoothSphere1 x
    have hA : (planarRot e0 e1 h01 (-(Real.pi / 2))).1 * (planarRot e0 e1 h01 θ).1 = (planarRot e0 e1 h01 (θ - Real.pi / 2)).1 := by
      have h := congrArg (fun g => (spinToSO (1 + k) g).1) (spinPlanarRot_add (1 + k) e0 e1 h01 (-(Real.pi / 2)) θ).symm
      rw [map_mul, spinToSO_spinPlanarRot, spinToSO_spinPlanarRot, spinToSO_spinPlanarRot] at h; simpa [sub_eq_add_neg, add_comm] using h
    dsimp only [hSec]
    rw [show hBase x = spinPlanarRot (1 + k) e0 e1 h01 θ * spinPlanarRot (1 + k) e1 e2 h12 (-θ) from Subtype.ext (Subtype.ext (hhRaw_eq x θ hx0 hx1)),
      map_mul, map_mul, spinToSO_spinPlanarRot, spinToSO_spinPlanarRot, spinToSO_spinPlanarRot]
    change _ * (_ * _) = _; rw [← Matrix.mul_assoc, hA]; exact planarRot_01_mul_12_eq_frame hk x θ hx0 hx1
  have hpos_eq : ∀ x : SmoothSphere 1, posUnitTangent1 s x = tCW x := fun x => by
    symm
    let Fx : Stiefel k (1 + k) := rotK k hk x • s1NormalFrame k (by omega) x
    have ht_norm : ‖tCW x‖ = 1 := by
      have hsq : ‖tCW x‖ ^ 2 = 1 := by rw [norm_padVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [sq, add_comm] using sphere1_sq_sum x
      nlinarith [norm_nonneg (tCW x)]
    have ht_mem : tCW x ∈ tangentSubspace 1 s.e x := by
      have horth : ∀ a : Fin k, ⟪tCW x, stiefelCol Fx a⟫ = 0 := fun a => by
        have hcol := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp (spinToSO (1 + k) (hSec x)).2.1) (Fin.castAdd k 0)) (Fin.natAdd 1 a)
        rw [hhSec_so x, Matrix.mul_apply, Matrix.one_apply_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)] at hcol
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        convert hcol using 1; exact Finset.sum_congr rfl fun r _ => by
          rw [Matrix.transpose_apply, frameMat1_castAdd, frameMat1_natAdd, star_trivial, mul_comm]; rfl
      have hnorm : tCW x ∈ (normalSubspace 1 s.e x)ᗮ := fun w hw => by
        have hproj := normalGaussMap_mulVec_padVec s.e_imm hN hw
        rw [← (show stiefelToGr (padStiefel hN Fx) = normalGaussMap 1 s.e s.e_imm hN x by
          dsimp only [Fx]; rw [padStiefel_smul, stiefelToGr_smul]; exact s1NormalFrame_toGr (by omega) hN x)] at hproj
        have h3 : (padStiefel hN Fx).1ᵀ *ᵥ (padVec hN (tCW x) : Fin N → ℝ) = 0 := by
          ext a; rw [Matrix.mulVec, dotProduct, sum_fin_pad_zero hN _ fun i hi => by rw [padVec_apply_ge hN _ hi, mul_zero]]
          have ha := horth a; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at ha
          change _ = (0 : ℝ); rw [← ha]
          exact Finset.sum_congr rfl fun r _ => by
            rw [Matrix.transpose_apply, padVec_apply_lt hN _ r.2, star_trivial]
            change (if hr : r.1 < 1 + k then Fx.1 ⟨r.1, hr⟩ a else 0) * ((tCW x) r) = _; rw [dif_pos r.2]; rfl
        have hproj' : ((padStiefel hN Fx).1 * (padStiefel hN Fx).1ᵀ) *ᵥ (padVec hN w : Fin N → ℝ) = (padVec hN w : Fin N → ℝ) := hproj
        have hdot := Matrix.dotProduct_mulVec (padVec hN (tCW x) : Fin N → ℝ) (padStiefel hN Fx).1 ((padStiefel hN Fx).1ᵀ *ᵥ (padVec hN w : Fin N → ℝ))
        rw [Matrix.mulVec_mulVec, hproj', ← Matrix.mulVec_transpose, h3, zero_dotProduct] at hdot
        have h1 : ⟪padVec hN (tCW x), padVec hN w⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hdot
        rwa [inner_padVec_left, projVec_padVec, real_inner_comm] at h1
      have hmem : tCW x ∈ (tangentSubspace 1 s.e x)ᗮᗮ := hnorm
      rwa [Submodule.orthogonal_orthogonal] at hmem
    exact posUnitTangent1_unique s ht_mem ht_norm (p := ⟨padStiefel hN Fx, stdSpinor k m⟩) rfl (by
      have hdet1 : (spinToSO (1 + k) (hSec x)).1.det = 1 := (spinToSO (1 + k) (hSec x)).2.2
      rw [show unpadStiefel hN (padStiefel hN Fx) _ = Fx from Subtype.ext (by ext r a; simp [padStiefel]),
        ← hhSec_so x, hdet1]; exact zero_lt_one)
  refine ⟨fun e₁ he₁ e₂ he₂ y hy1 hy2 => ?_, ⟨?_⟩⟩
  · rcases he₂ with ⟨c₂, hc₂, rfl⟩
    exact (thetaToOriented1 s).orientAtlas_pos e₁ he₁ (OrientedSmoothManifold1.negChart c₂)
      ⟨orientedSmoothSphere1.reverse.orientAtlas_subset ⟨c₂, hc₂, rfl⟩, fun (z : SmoothSphere 1) hz => by
        change 0 < ⟪posUnitTangent1 s z, chartTan1 (s1Embed k (by omega)) (OrientedSmoothManifold1.negChart c₂) z⟫
        rw [hpos_eq z, chartTan1_negChart (contMDiff_s1Embed k (by omega)) (orientedSmoothSphere1.orientAtlas_subset hc₂) hz,
          inner_neg_right, neg_pos]
        exact s1_stereo_tCW_neg (by omega) hc₂ hz⟩ y ⟨hy1, hy2⟩
  · let σ : SmoothSphere 1 → (thetaToSpinStructure1 s).Total := fun x =>
      spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) s.lift.lift (thetaFrameMap1 s) (thetaFrameMap1_equiv s) x
        ⟨padStiefel hN (rotK k hk x • s1NormalFrame k (by omega) x), stdSpinor k m⟩ rfl (hSec x) (Subtype.ext <| by
          change (spinToSO (1 + k) (hSec x)).1 = frameMat1 (posUnitTangent1 s x) _
          rw [hhSec_so x, hpos_eq x]; congr 1; exact Subtype.ext (by ext r a; simp [padStiefel]))
    have hσ_cont : Continuous σ := continuous_spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) s.lift.lift
      (thetaFrameMap1 s) (thetaFrameMap1_equiv s) id
      (fun x => ⟨padStiefel hN (rotK k hk x • s1NormalFrame k (by omega) x), stdSpinor k m⟩) hSec continuous_id
      (principalTotalHomeoProd.symm.continuous.comp <| ((continuous_padStiefel hN).comp (continuous_smul.comp
        ((continuous_rotK k hk).prodMk (s1NormalFrame k (by omega)).continuous))).prodMk continuous_const)
      (continuous_const.mul hhBase_cont) (fun _ => rfl) _
    exact SmoothDoubleCover.isoTrans
      (SmoothDoubleCover.isoOfContinuousMap (P₁ := lieSpinCircle.pullback (contMDiff_id (I := 𝓡 1))) (P₂ := lieSpinCircle)
        (fun p => p.1.2) (continuous_snd.comp continuous_subtype_val) (fun p => p.2.symm) (fun _ => rfl))
      ((thetaToSpinStructure1 s).isoTrivialOfSection σ hσ_cont (fun _ => rfl))

end SymmetryPhysics.Topology.GeometricBordism.Theta
