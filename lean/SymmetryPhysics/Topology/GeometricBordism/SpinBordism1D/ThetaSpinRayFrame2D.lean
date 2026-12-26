/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ThetaSpinToOriented2D

/-!
# Oriented Tangent Ray Frame and 2D Spin Double Cover on a Bordism Slab

Constructs the continuous oriented orthonormal tangent frame `(rayVec1, rayVec2)` on
`UnitTangentBundle2 B.Slab`, the `SpinGroup k`-equivariant `SO(1 + k + 1)` frame map
`thetaFrameMap2`, and the induced 2D spin structure `thetaBordismToSpinStructure2` (with
`fiber_connected` proved by lifting `spinPlanarRot` in the `(0, Fin.last (1 + k))` plane).
-/

noncomputable section

open Matrix Set Metric Topology TopologicalSpace Manifold ContDiff Function
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section RayFrame2D

variable {k N m : ℕ} {hN : 1 + k ≤ N} {hN1 : 1 + k + 1 ≤ N}
  {s t : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}

private abbrev raySphere (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) : SmoothSphere 1 := z.2
private def rayVec1Raw (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) :
    EuclideanSpace ℝ (Fin (1 + k + 1)) :=
  mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) z.proj (e2ToR2.symm (raySphere B z).1)

/-- Unit ambient tangent vector `rayVec1 B z ∈ T_{z.proj} B.Slab ⊆ ℝ^{1+k+1}` of a tangent ray `z`. -/
def rayVec1 (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) :
    EuclideanSpace ℝ (Fin (1 + k + 1)) := ‖rayVec1Raw B z‖⁻¹ • rayVec1Raw B z

lemma rayVec1_raw_ne (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) : rayVec1Raw B z ≠ 0 :=
  fun h0 => ne_zero_of_mem_unit_sphere (raySphere B z) (e2ToR2.symm.injective
    ((mfderiv_slabE_injective B z.proj (h0.trans (map_zero _).symm)).trans (map_zero _).symm))

lemma rayVec1_mem (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) :
    rayVec1 B z ∈ tangentSubspace 2 B.E z.proj.1 := Submodule.smul_mem _ _ (range_mfderiv_slabE B z.proj ▸ ⟨_, rfl⟩)

lemma rayVec1_norm (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) : ‖rayVec1 B z‖ = 1 := by
  dsimp only [rayVec1]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rayVec1_raw_ne B z))]

lemma continuous_rayVec1 (B : ThetaBordism hN1 s t) : Continuous (rayVec1 B) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let iW : atlas H2 B.Slab := achart H2 z₀.proj
  have hiW_max : iW.1 ∈ IsManifold.maximalAtlas J2 ∞ B.Slab := IsManifold.subset_maximalAtlas iW.2
  let triv := (unitTangentCore B.Slab).localTriv iW
  have hz₀_tr : z₀ ∈ triv.source := mem_chart_source H2 z₀.proj
  have hproj_cont : Continuous (fun z : UnitTangentBundle2 B.Slab => z.proj) :=
    FiberBundle.continuous_proj (SmoothSphere 1) (unitTangentCore B.Slab).Fiber
  let vLoc : UnitTangentBundle2 B.Slab → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun z =>
    chartDeriv2 B iW.1 z.proj (e2ToR2.symm (triv z).2.1)
  have hvLoc_cont : ContinuousOn vLoc triv.source :=
    ((continuousOn_chartDeriv2 B hiW_max).comp hproj_cont.continuousOn fun _ hz => hz).clm_apply
      ((e2ToR2.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).comp_continuousOn triv.continuousOn_toFun)
  have heq : ∀ z ∈ triv.source, rayVec1 B z = ‖vLoc z‖⁻¹ • vLoc z := fun z hz => by
    let u : SmoothSphere 1 := raySphere B z
    let M : E2 →L[ℝ] E2 := (tangentBundleCore J2 B.Slab).coordChange (achart H2 z.proj) iW z.proj
    have hM_ne : M (e2ToR2.symm u.1) ≠ 0 := fun h0 => by
      have hback := (tangentBundleCore J2 B.Slab).coordChange_comp (achart H2 z.proj) iW (achart H2 z.proj) z.proj
        ⟨⟨mem_chart_source H2 z.proj, hz⟩, mem_chart_source H2 z.proj⟩ (e2ToR2.symm u.1)
      rw [h0, map_zero, (tangentBundleCore J2 B.Slab).coordChange_self _ _ (mem_chart_source H2 z.proj)] at hback
      exact ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (by simpa using hback.symm))
    have htriv : (triv z).2 = actUnit M u := rfl
    have he2 : e2ToR2.symm (triv z).2.1 = ‖e2ToR2 (M (e2ToR2.symm u.1))‖⁻¹ • M (e2ToR2.symm u.1) := by
      rw [htriv]; unfold actUnit
      rw [normalizeR2_of_ne_zero (fun h => hM_ne (e2ToR2.injective (by simpa using h))), map_smul, e2ToR2.symm_apply_apply]
    have hch : chartDeriv2 B iW.1 z.proj (M (e2ToR2.symm u.1)) = rayVec1Raw B z := by
      rw [chartDeriv2_eq_mfderiv_comp B hiW_max hz]
      change (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) z.proj)
        ((fderivWithin ℝ (((chartAt H2 z.proj).extend J2) ∘ (iW.1.extend J2).symm)
          (range J2) (iW.1.extend J2 z.proj)) (M (e2ToR2.symm u.1))) = _
      have hcomp := chart_extend_fderiv_bijective (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 z.proj)) hiW_max
        (mem_chart_source H2 z.proj) hz
      have hM_eq : M = fderivWithin ℝ (iW.1.extend J2 ∘ ((chartAt H2 z.proj).extend J2).symm)
          (range J2) ((chartAt H2 z.proj).extend J2 z.proj) := by
        dsimp only [M]; rw [tangentBundleCore_coordChange]; rfl
      have hid : (fderivWithin ℝ (((chartAt H2 z.proj).extend J2) ∘ (iW.1.extend J2).symm)
          (range J2) (iW.1.extend J2 z.proj)) (M (e2ToR2.symm u.1)) = e2ToR2.symm u.1 := by
        rw [hM_eq]; exact DFunLike.congr_fun hcomp (e2ToR2.symm u.1)
      rw [hid]; rfl
    have hc_pos : 0 < ‖e2ToR2 (M (e2ToR2.symm u.1))‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr fun h => hM_ne (e2ToR2.injective (by simpa using h)))
    have hvL : vLoc z = ‖e2ToR2 (M (e2ToR2.symm u.1))‖⁻¹ • rayVec1Raw B z := by
      dsimp only [vLoc]; rw [he2, map_smul, hch]
    rw [hvL, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_inv, smul_smul, inv_inv,
      mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (fun h => hM_ne (e2ToR2.injective (by simpa using h)))), one_mul]; rfl
  have hvLoc_ne : ∀ z ∈ triv.source, vLoc z ≠ 0 := fun z hz h0 => by
    have := rayVec1_norm B z; rw [heq z hz, h0, smul_zero, norm_zero] at this; norm_num at this
  exact (((hvLoc_cont.norm.inv₀ fun z hz => norm_ne_zero_iff.mpr (hvLoc_ne z hz)).smul hvLoc_cont).continuousAt
    (triv.open_source.mem_nhds hz₀_tr)).congr
    (Filter.Eventually.mono (triv.open_source.mem_nhds hz₀_tr) fun z hz => (heq z hz).symm)

private lemma inner_ortho_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b₁ b₂ : E} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb12 : ⟪b₁, b₂⟫ = 0) (x₁ x₂ y₁ y₂ : ℝ) :
    ⟪x₁ • b₁ + x₂ • b₂, y₁ • b₁ + y₂ • b₂⟫ = x₁ * y₁ + x₂ * y₂ := by
  have hb21 : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm]; exact hb12
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hb₁, hb₂, hb12, hb21]; ring

private lemma norm_sq_ortho_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b₁ b₂ : E} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb12 : ⟪b₁, b₂⟫ = 0) (x₁ x₂ : ℝ) :
    ‖x₁ • b₁ + x₂ • b₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ortho_pair hb₁ hb₂ hb12]; ring

/-- Pure 2×2 orthogonal-matrix identity: orthonormal columns imply orthonormal rows. -/
private lemma ortho2_rows {p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ ^ 2 + p₂ ^ 2 = 1) (hq : q₁ ^ 2 + q₂ ^ 2 = 1)
    (hpq : p₁ * q₁ + p₂ * q₂ = 0) :
    p₁ ^ 2 + q₁ ^ 2 = 1 ∧ p₂ ^ 2 + q₂ ^ 2 = 1 ∧ p₁ * p₂ + q₁ * q₂ = 0 := by
  have hd : (p₁ * q₂ - p₂ * q₁) ^ 2 = 1 := by
    have hprod : (p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2) = 1 := by rw [hp, hq, mul_one]
    have hsq : (p₁ * q₁ + p₂ * q₂) ^ 2 = 0 := by rw [hpq]; ring
    linear_combination hprod - hsq
  rcases sq_eq_one_iff.mp hd with h1 | hm1
  · rw [show q₁ = -p₂ by linear_combination p₁ * hpq - p₂ * h1 - q₁ * hp,
      show q₂ = p₁ by linear_combination p₂ * hpq + p₁ * h1 - q₂ * hp]
    exact ⟨by linear_combination hp, by linear_combination hp, by ring⟩
  · rw [show q₁ = p₂ by linear_combination p₁ * hpq - p₂ * hm1 - q₁ * hp,
      show q₂ = -p₁ by linear_combination p₂ * hpq + p₁ * hm1 - q₂ * hp]
    exact ⟨by linear_combination hp, by linear_combination hp, by ring⟩

/-- Local Gram–Schmidt oriented orthonormal basis `(b₁, b₂)` of `tangentSubspace 2 B.E w.1`. -/
private def gsBasis (B : ThetaBordism hN1 s t) (eW : OpenPartialHomeomorph B.Slab H2) (w : B.Slab) :
    EuclideanSpace ℝ (Fin (1 + k + 1)) × EuclideanSpace ℝ (Fin (1 + k + 1)) :=
  let w₁ := chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0)
  let w₂ := chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)
  let b₁ := ‖w₁‖⁻¹ • w₁
  let w₂' := w₂ - ⟪b₁, w₂⟫ • b₁
  (b₁, ‖w₂'‖⁻¹ • w₂')

private lemma gsBasis_spec (B : ThetaBordism hN1 s t) {eW : OpenPartialHomeomorph B.Slab H2}
    (heW : eW ∈ (thetaBordismToOriented2 B).orientAtlas) {w : B.Slab} (hw : w ∈ eW.source) :
    let b := gsBasis B eW w
    b.1 ∈ tangentSubspace 2 B.E w.1 ∧ b.2 ∈ tangentSubspace 2 B.E w.1 ∧
    ‖b.1‖ = 1 ∧ ‖b.2‖ = 1 ∧ ⟪b.1, b.2⟫ = 0 ∧
    (frameMat2 b.1 b.2 (repFrame2 B w)).det = 1 ∧
    ∀ v ∈ tangentSubspace 2 B.E w.1, v = ⟪b.1, v⟫ • b.1 + ⟪b.2, v⟫ • b.2 := by
  intro b; have ⟨hinj, hrng, _⟩ := chartDeriv2_spec B heW.1 hw
  set w₁ := chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0)
  set w₂ := chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)
  set b₁ := ‖w₁‖⁻¹ • w₁
  set w₂' := w₂ - ⟪b₁, w₂⟫ • b₁
  set b₂ := ‖w₂'‖⁻¹ • w₂'
  have hb1 : b.1 = b₁ := rfl
  have hb2 : b.2 = b₂ := rfl
  have hw₁_ne : w₁ ≠ 0 := fun h => by
    have := hinj (h.trans (map_zero _).symm)
    have h0 := congrArg (fun p : E2 => p.1 0) this; simp at h0
  have hb₁_norm : ‖b₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne)]
  have hw₂'_ne : w₂' ≠ 0 := fun h => by
    have hlin : chartDeriv2 B eW w ((-(⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • (EuclideanSpace.single 0 1, 0) +
        (0, EuclideanSpace.single 0 1)) = 0 := by
      rw [map_add, map_smul]; change (-(⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • w₁ + w₂ = 0
      have : w₂ - ⟪b₁, w₂⟫ • (‖w₁‖⁻¹ • w₁) = 0 := h
      rw [smul_smul] at this; rw [neg_smul]; abel_nf at this ⊢; exact this
    have := hinj (hlin.trans (map_zero _).symm)
    have h0 := congrArg (fun p : E2 => p.2 0) this; simp at h0
  have hb₂_norm : ‖b₂‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₂'_ne)]
  have hb12 : ⟪b₁, b₂⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb₁_norm]; ring
  have h1m : w₁ ∈ tangentSubspace 2 B.E w.1 := hrng ▸ ⟨(EuclideanSpace.single 0 1, 0), rfl⟩
  have h2m : w₂ ∈ tangentSubspace 2 B.E w.1 := hrng ▸ ⟨(0, EuclideanSpace.single 0 1), rfl⟩
  have hb₁_m : b₁ ∈ tangentSubspace 2 B.E w.1 := Submodule.smul_mem _ _ h1m
  have hb₂_m : b₂ ∈ tangentSubspace 2 B.E w.1 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ h2m (Submodule.smul_mem _ _ hb₁_m))
  have horth : frameMat2 b₁ b₂ (repFrame2 B w) ∈ Matrix.orthogonalGroup (Fin (1 + k + 1)) ℝ :=
    frameMat2_orth hb₁_norm hb₂_norm hb12
      (fun a => by
        change ⟪b₁, stiefelCol (unpadStiefel hN1 _ _) a⟫ = 0
        rw [stiefelCol_unpadStiefel]
        exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
          (spinLift_stiefelToGr B.lift (Quotient.exists_rep (B.lift.lift w.1)).choose_spec) hb₁_m a)
      (fun a => by
        change ⟪b₂, stiefelCol (unpadStiefel hN1 _ _) a⟫ = 0
        rw [stiefelCol_unpadStiefel]
        exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
          (spinLift_stiefelToGr B.lift (Quotient.exists_rep (B.lift.lift w.1)).choose_spec) hb₂_m a)
  have hdet_sq : ((frameMat2 b₁ b₂ (repFrame2 B w)).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k + 1)) ℝ).mp horth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq (frameMat2 b₁ b₂ (repFrame2 B w)).det]
  have hdet_pos : 0 < (frameMat2 b₁ b₂ (repFrame2 B w)).det := by
    have hb1_eq : b₁ = ‖w₁‖⁻¹ • w₁ + (0 : ℝ) • w₂ := by simp [b₁]
    have hb2_eq : b₂ = (-(‖w₂'‖⁻¹ * ⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • w₁ + ‖w₂'‖⁻¹ • w₂ := by
      dsimp only [b₂, w₂', b₁]; rw [smul_sub, smul_smul, smul_smul]; module
    rw [hb1_eq, hb2_eq, frameMat2_det_linearComb]
    have hc : 0 < ‖w₁‖⁻¹ * ‖w₂'‖⁻¹ :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw₁_ne)) (inv_pos.mpr (norm_pos_iff.mpr hw₂'_ne))
    have hpos : 0 < (frameMat2 w₁ w₂ (repFrame2 B w)).det := heW.2 w hw
    nlinarith
  have hdet1 : (frameMat2 b₁ b₂ (repFrame2 B w)).det = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1; exact h1; linarith
  rw [hb1, hb2]
  refine ⟨hb₁_m, hb₂_m, hb₁_norm, hb₂_norm, hb12, hdet1, fun v hv => ?_⟩
  rcases hrng.symm ▸ hv with ⟨q, rfl⟩
  have hq : (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1))) = (q.1 0) • w₁ + (q.2 0) • w₂ := by
    have hd : q = (q.1 0) • (EuclideanSpace.single 0 1, 0) + (q.2 0) • (0, EuclideanSpace.single 0 1) :=
      Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) (by ext i; rw [Subsingleton.elim i 0]; simp)
    conv_lhs => rw [hd]; rw [map_add, map_smul, map_smul]
  have hw1_eq : w₁ = ‖w₁‖ • b₁ := by
    dsimp only [b₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne), one_smul]
  have hw2_eq : w₂ = ⟪b₁, w₂⟫ • b₁ + ‖w₂'‖ • b₂ := by
    have hcancel : ‖w₂'‖ • b₂ = w₂' := by
      dsimp only [b₂]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₂'_ne), one_smul]
    rw [hcancel]; dsimp only [w₂']; abel
  have hsp : (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1))) =
      (q.1 0 * ‖w₁‖ + q.2 0 * ⟪b₁, w₂⟫) • b₁ + (q.2 0 * ‖w₂'‖) • b₂ := by
    calc (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1)))
        = q.1 0 • w₁ + q.2 0 • w₂ := hq
      _ = q.1 0 • (‖w₁‖ • b₁) + q.2 0 • (⟪b₁, w₂⟫ • b₁ + ‖w₂'‖ • b₂) := by rw [← hw1_eq, ← hw2_eq]
      _ = (q.1 0 * ‖w₁‖ + q.2 0 * ⟪b₁, w₂⟫) • b₁ + (q.2 0 * ‖w₂'‖) • b₂ := by module
  have hc1 : ⟪b₁, (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1)))⟫ =
      q.1 0 * ‖w₁‖ + q.2 0 * ⟪b₁, w₂⟫ := by
    have hb1' : b₁ = (1 : ℝ) • b₁ + (0 : ℝ) • b₂ := by simp
    conv_lhs => rw [hb1', hsp]
    rw [inner_ortho_pair hb₁_norm hb₂_norm hb12]; ring
  have hc2 : ⟪b₂, (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1)))⟫ =
      q.2 0 * ‖w₂'‖ := by
    have hb2' : b₂ = (0 : ℝ) • b₁ + (1 : ℝ) • b₂ := by simp
    conv_lhs => rw [hb2', hsp]
    rw [inner_ortho_pair hb₁_norm hb₂_norm hb12]; ring
  change (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1))) =
    ⟪b₁, (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1)))⟫ • b₁ +
    ⟪b₂, (chartDeriv2 B eW w q : EuclideanSpace ℝ (Fin (1 + k + 1)))⟫ • b₂
  rw [hc1, hc2]; exact hsp

/-- Unique unit tangent vector `rayVec2 B z ∈ T_{z.proj} B.Slab` orthogonal to `rayVec1 B z` with
`det (frameMat2 (rayVec1 B z) (rayVec2 B z) F') = 1`. -/
def rayVec2 (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) :
    EuclideanSpace ℝ (Fin (1 + k + 1)) :=
  let b := gsBasis B ((thetaBordismToOriented2 B).orientAtlas_cover z.proj).choose z.proj
  (-⟪b.2, rayVec1 B z⟫) • b.1 + ⟪b.1, rayVec1 B z⟫ • b.2

lemma rayVec2_spec (B : ThetaBordism hN1 s t) (z : UnitTangentBundle2 B.Slab) :
    rayVec2 B z ∈ tangentSubspace 2 B.E z.proj.1 ∧ ‖rayVec2 B z‖ = 1 ∧ ⟪rayVec1 B z, rayVec2 B z⟫ = 0 ∧
    ∀ (p : SpinPrincipal k N m) (hp : Quotient.mk _ p = B.lift.lift z.proj.1),
      (frameMat2 (rayVec1 B z) (rayVec2 B z) (unpadStiefel hN1 p.frame fun _ hi a =>
        stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift hp) hi a)).det = 1 := by
  let eW := ((thetaBordismToOriented2 B).orientAtlas_cover z.proj).choose
  have ⟨heW, hw⟩ := ((thetaBordismToOriented2 B).orientAtlas_cover z.proj).choose_spec
  have ⟨hb₁m, hb₂m, hb₁n, hb₂n, hb12, hdet1, hspan⟩ := gsBasis_spec B heW hw
  let b := gsBasis B eW z.proj
  let c := ⟪b.1, rayVec1 B z⟫; let s₀ := ⟪b.2, rayVec1 B z⟫
  have hv1 : rayVec1 B z = c • b.1 + s₀ • b.2 := hspan (rayVec1 B z) (rayVec1_mem B z)
  have hcs : c ^ 2 + s₀ ^ 2 = 1 := by
    have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 c s₀; rw [← hv1, rayVec1_norm B z, one_pow] at hsq; linarith
  have hv2_eq : rayVec2 B z = (-s₀) • b.1 + c • b.2 := rfl
  have hv2_norm : ‖rayVec2 B z‖ = 1 := by
    have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 (-s₀) c; rw [← hv2_eq] at hsq
    nlinarith [norm_nonneg (rayVec2 B z)]
  have h12 : ⟪rayVec1 B z, rayVec2 B z⟫ = 0 := by
    rw [hv1, hv2_eq, inner_ortho_pair hb₁n hb₂n hb12]; ring
  refine ⟨hv2_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hb₁m) (Submodule.smul_mem _ _ hb₂m),
    hv2_norm, h12, fun p hp => ?_⟩
  rw [frameMat2_det_eq_repFrame2 B z.proj _ _ hp, hv2_eq, hv1, frameMat2_det_linearComb, hdet1]; nlinarith

lemma rayVec2_unique (B : ThetaBordism hN1 s t) {z : UnitTangentBundle2 B.Slab}
    {v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))} (hv₂m : v₂ ∈ tangentSubspace 2 B.E z.proj.1)
    (hv₂n : ‖v₂‖ = 1) (h12 : ⟪rayVec1 B z, v₂⟫ = 0)
    (hdet : 0 < (frameMat2 (rayVec1 B z) v₂ (repFrame2 B z.proj)).det) : v₂ = rayVec2 B z := by
  let eW := ((thetaBordismToOriented2 B).orientAtlas_cover z.proj).choose
  have ⟨heW, hw⟩ := ((thetaBordismToOriented2 B).orientAtlas_cover z.proj).choose_spec
  have ⟨_, _, hb₁n, hb₂n, hb12, hdet1, hspan⟩ := gsBasis_spec B heW hw
  let b := gsBasis B eW z.proj
  let c := ⟪b.1, rayVec1 B z⟫; let s₀ := ⟪b.2, rayVec1 B z⟫
  have hv1 : rayVec1 B z = c • b.1 + s₀ • b.2 := hspan (rayVec1 B z) (rayVec1_mem B z)
  let a₁ := ⟪b.1, v₂⟫; let a₂ := ⟪b.2, v₂⟫
  have hv2 : v₂ = a₁ • b.1 + a₂ • b.2 := hspan v₂ hv₂m
  have hcs : c ^ 2 + s₀ ^ 2 = 1 := by
    have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 c s₀; rw [← hv1, rayVec1_norm B z, one_pow] at hsq; linarith
  have ha : a₁ ^ 2 + a₂ ^ 2 = 1 := by
    have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 a₁ a₂; rw [← hv2, hv₂n, one_pow] at hsq; linarith
  have horth : c * a₁ + s₀ * a₂ = 0 := by rw [hv1, hv2, inner_ortho_pair hb₁n hb₂n hb12] at h12; exact h12
  have hpos : 0 < c * a₂ - a₁ * s₀ := by rw [hv1, hv2, frameMat2_det_linearComb, hdet1, mul_one] at hdet; exact hdet
  have hsq_eq : (c * a₂ - a₁ * s₀) ^ 2 = 1 := by
    have hprod : (c ^ 2 + s₀ ^ 2) * (a₁ ^ 2 + a₂ ^ 2) = 1 := by rw [hcs, ha, mul_one]
    have h0 : (c * a₁ + s₀ * a₂) ^ 2 = 0 := by rw [horth]; ring
    linear_combination hprod - h0
  have hval : c * a₂ - a₁ * s₀ = 1 := by nlinarith
  rw [hv2, show a₁ = -s₀ by linear_combination c * horth - s₀ * hval - a₁ * hcs,
    show a₂ = c by linear_combination s₀ * horth + c * hval - a₂ * hcs]; rfl

lemma continuous_rayVec2 (B : ThetaBordism hN1 s t) : Continuous (rayVec2 B) := by
  rw [continuous_iff_continuousAt]; intro z₀
  obtain ⟨eW, heW, hw₀⟩ := (thetaBordismToOriented2 B).orientAtlas_cover z₀.proj
  have hfd := continuousOn_chartDeriv2 B heW.1
  have hproj_cont : Continuous (fun z : UnitTangentBundle2 B.Slab => z.proj) :=
    FiberBundle.continuous_proj (SmoothSphere 1) (unitTangentCore B.Slab).Fiber
  have hw₁_ne : ∀ w ∈ eW.source, chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0) ≠ 0 := fun w hw h0 => by
    have := (chartDeriv2_spec B heW.1 hw).1 (h0.trans (map_zero _).symm)
    have h := congrArg (fun p : E2 => p.1 0) this; simp at h
  let b₁ : B.Slab → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun w => (gsBasis B eW w).1
  let b₂ : B.Slab → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun w => (gsBasis B eW w).2
  have hb₁_cont : ContinuousOn b₁ eW.source :=
    (((hfd.clm_apply continuousOn_const).norm.inv₀ fun w hw => norm_ne_zero_iff.mpr (hw₁_ne w hw)).smul
      (hfd.clm_apply continuousOn_const))
  let w₂'Fun : B.Slab → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun w =>
    chartDeriv2 B eW w (0, EuclideanSpace.single 0 1) - ⟪b₁ w, chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)⟫ • b₁ w
  have hw₂'_ne : ∀ w ∈ eW.source, w₂'Fun w ≠ 0 := fun w hw h0 => by
    have h1 : ‖‖w₂'Fun w‖⁻¹ • w₂'Fun w‖ = 1 := (gsBasis_spec B heW hw).2.2.2.1
    rw [h0, smul_zero, norm_zero] at h1; norm_num at h1
  have hw₂'_cont : ContinuousOn w₂'Fun eW.source :=
    (hfd.clm_apply continuousOn_const).sub
      ((ContinuousOn.inner (𝕜 := ℝ) hb₁_cont (hfd.clm_apply continuousOn_const)).smul hb₁_cont)
  have hb₂_cont : ContinuousOn b₂ eW.source :=
    (hw₂'_cont.norm.inv₀ fun w hw => norm_ne_zero_iff.mpr (hw₂'_ne w hw)).smul hw₂'_cont
  let U : Set (UnitTangentBundle2 B.Slab) := (fun z : UnitTangentBundle2 B.Slab => z.proj) ⁻¹' eW.source
  have hUo : IsOpen U := eW.open_source.preimage hproj_cont
  let v₂ : UnitTangentBundle2 B.Slab → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun z =>
    (-⟪b₂ z.proj, rayVec1 B z⟫) • b₁ z.proj + ⟪b₁ z.proj, rayVec1 B z⟫ • b₂ z.proj
  have hv₂_cont : ContinuousOn v₂ U :=
    (((ContinuousOn.inner (𝕜 := ℝ) (hb₂_cont.comp hproj_cont.continuousOn fun _ hz => hz)
        (continuous_rayVec1 B).continuousOn).neg).smul
      (hb₁_cont.comp hproj_cont.continuousOn fun _ hz => hz)).add
    (((ContinuousOn.inner (𝕜 := ℝ) (hb₁_cont.comp hproj_cont.continuousOn fun _ hz => hz)
        (continuous_rayVec1 B).continuousOn)).smul
      (hb₂_cont.comp hproj_cont.continuousOn fun _ hz => hz))
  exact (hv₂_cont.continuousAt (hUo.mem_nhds hw₀)).congr (Filter.Eventually.mono (hUo.mem_nhds hw₀) fun z hz => by
    have ⟨hb₁m, hb₂m, hb₁n, hb₂n, hb12, hdet1, hspan⟩ := gsBasis_spec B heW hz
    let c := ⟪b₁ z.proj, rayVec1 B z⟫; let s₀ := ⟪b₂ z.proj, rayVec1 B z⟫
    have hv1 : rayVec1 B z = c • b₁ z.proj + s₀ • b₂ z.proj := hspan (rayVec1 B z) (rayVec1_mem B z)
    have hcs : c ^ 2 + s₀ ^ 2 = 1 := by
      have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 c s₀; rw [← hv1, rayVec1_norm B z, one_pow] at hsq; linarith
    refine rayVec2_unique B (Submodule.add_mem _ (Submodule.smul_mem _ _ hb₁m) (Submodule.smul_mem _ _ hb₂m)) ?_ ?_ ?_
    · have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 (-s₀) c
      change ‖(-s₀) • b₁ z.proj + c • b₂ z.proj‖ = 1; nlinarith [norm_nonneg (v₂ z)]
    · change ⟪rayVec1 B z, (-s₀) • b₁ z.proj + c • b₂ z.proj⟫ = 0
      rw [hv1, inner_ortho_pair hb₁n hb₂n hb12]; ring
    · change 0 < (frameMat2 (rayVec1 B z) ((-s₀) • b₁ z.proj + c • b₂ z.proj) (repFrame2 B z.proj)).det
      rw [hv1, frameMat2_det_linearComb, hdet1]; nlinarith)

/-! ### 2. Equivariant `SO(1 + k + 1)` Frame Map and 2D Spin Structure -/

/-- Lift map `UnitTangentBundle2 B.Slab → BSpin(k, N, m)` factoring through `B.Slab`. -/
def bordismRayLift (B : ThetaBordism hN1 s t) : C(UnitTangentBundle2 B.Slab, (spinStructure k N m).B) :=
  B.lift.lift.comp ⟨fun z : UnitTangentBundle2 B.Slab => z.proj.1,
    continuous_subtype_val.comp (FiberBundle.continuous_proj (SmoothSphere 1) (unitTangentCore B.Slab).Fiber)⟩

/-- Frame map `SpinLiftFiber (bordismRayLift B) → SO(1 + k + 1)` sending `(z, p) ↦ [rayVec1 z | F' | rayVec2 z]`. -/
def thetaFrameMap2 (B : ThetaBordism hN1 s t) :
    C(SpinLiftFiber (bordismRayLift B), Matrix.specialOrthogonalGroup (Fin (1 + k + 1)) ℝ) where
  toFun zp :=
    let hp : Quotient.mk _ zp.1.2 = B.lift.lift zp.1.1.proj.1 := zp.2
    let F' := unpadStiefel hN1 zp.1.2.frame fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift hp) hi a
    ⟨frameMat2 (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) F',
      frameMat2_orth (rayVec1_norm B zp.1.1) (rayVec2_spec B zp.1.1).2.1 (rayVec2_spec B zp.1.1).2.2.1
        (fun a => by
          dsimp only [F']; rw [stiefelCol_unpadStiefel]
          exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
            (spinLift_stiefelToGr B.lift hp) (rayVec1_mem B zp.1.1) a)
        (fun a => by
          dsimp only [F']; rw [stiefelCol_unpadStiefel]
          exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
            (spinLift_stiefelToGr B.lift hp) (rayVec2_spec B zp.1.1).1 a),
      (rayVec2_spec B zp.1.1).2.2.2 zp.1.2 hp⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun r => continuous_pi fun j =>
    fin_cases_2 (P := fun j => Continuous (fun zp : SpinLiftFiber (bordismRayLift B) =>
        frameMat2 (rayVec1 B zp.1.1) (rayVec2 B zp.1.1)
          (unpadStiefel hN1 zp.1.2.frame fun _ hi a =>
            stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift zp.2) hi a) r j))
      (((EuclideanSpace.proj r).continuous.comp
          ((continuous_rayVec1 B).comp (continuous_fst.comp continuous_subtype_val))).congr
        fun zp => (frameMat2_zero (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) _ r).symm)
      (((EuclideanSpace.proj r).continuous.comp
          ((continuous_rayVec2 B).comp (continuous_fst.comp continuous_subtype_val))).congr
        fun zp => (frameMat2_last (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) _ r).symm)
      (fun a => ((continuous_apply a).comp ((continuous_apply (⟨r.1, lt_of_lt_of_le r.2 hN1⟩ : Fin N)).comp
          ((continuous_subtype_val (p := fun M : Matrix (Fin N) (Fin k) ℝ => Mᵀ * M = 1)).comp
            ((continuous_fst (X := Stiefel k N) (Y := RealSpinorSphere k (m + 1))).comp
              (principalTotalHomeoProd.continuous.comp (continuous_snd.comp continuous_subtype_val)))))).congr
        fun zp => (frameMat2_norm (rayVec1 B zp.1.1) (rayVec2 B zp.1.1)
          (unpadStiefel hN1 zp.1.2.frame fun _ hi a =>
            stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift zp.2) hi a) r a).symm) j) _

lemma thetaFrameMap2_equiv (B : ThetaBordism hN1 s t) (zp : SpinLiftFiber (bordismRayLift B)) (g : SpinGroup k) :
    thetaFrameMap2 B ⟨(zp.1.1, g • zp.1.2), (spinPrincipal_mk_smul zp.1.2 g).trans zp.2⟩ =
      thetaFrameMap2 B zp * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g))⁻¹ :=
  Subtype.ext (by
    have hmul : ((thetaFrameMap2 B zp * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g))⁻¹).1) =
        (thetaFrameMap2 B zp).1 * ((spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1) := by
      rw [map_inv]; rfl
    rw [hmul]
    let Fg := unpadStiefel hN1 (g • zp.1.2).frame fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1
        (spinLift_stiefelToGr B.lift ((spinPrincipal_mk_smul zp.1.2 g).trans zp.2)) hi a
    let F0 := unpadStiefel hN1 zp.1.2.frame fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift zp.2) hi a
    change frameMat2 (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) Fg =
      frameMat2 (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) F0 * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1
    have hFg : Fg = ((soToOrthogonal k) (spinToSO k g)) • F0 := Subtype.ext rfl
    rw [hFg]
    exact frameMat2_mul_spinEmbed_inv (rayVec1 B zp.1.1) (rayVec2 B zp.1.1) F0 g)

/-- Explicit `2π`-periodic smooth loop parametrizing the unit tangent circle over `w : B.Slab`. -/
private lemma exists_fiber_ray_loop (B : ThetaBordism hN1 s t) (w : B.Slab) :
    let z₀ : UnitTangentBundle2 B.Slab := ⟨w, smoothSphereBasepoint 1⟩
    let v₁₀ := rayVec1 B z₀; let v₂₀ := rayVec2 B z₀
    ∃ γ : ℝ → UnitTangentBundle2 B.Slab,
      Continuous γ ∧ (∀ θ, (γ θ).proj = w) ∧ (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
      (∀ θ, rayVec1 B (γ θ) = Real.cos θ • v₁₀ + Real.sin θ • v₂₀ ∧
        rayVec2 B (γ θ) = (-Real.sin θ) • v₁₀ + Real.cos θ • v₂₀) ∧
      (∀ z : UnitTangentBundle2 B.Slab, z.proj = w → ∃ θ₀ : ℝ, γ θ₀ = z) := by
  intro z₀ v₁₀ v₂₀
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (B.lift.lift w.1)
  obtain ⟨u₁, hu₁⟩ := (range_mfderiv_slabE B w).symm ▸ (rayVec1_mem B z₀)
  obtain ⟨u₂, hu₂⟩ := (range_mfderiv_slabE B w).symm ▸ (rayVec2_spec B z₀).1
  have hu₁' : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w u₁ : EuclideanSpace ℝ (Fin (1 + k + 1))) = v₁₀ := hu₁
  have hu₂' : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w u₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) = v₂₀ := hu₂
  let γVec : ℝ → E2 := fun θ => Real.cos θ • (u₁ : E2) + Real.sin θ • (u₂ : E2)
  have hγVec_eval : ∀ θ : ℝ, (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w (γVec θ) :
      EuclideanSpace ℝ (Fin (1 + k + 1))) = Real.cos θ • v₁₀ + Real.sin θ • v₂₀ := fun θ => by
    change (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w (Real.cos θ • u₁ + Real.sin θ • u₂) : _) = _
    rw [map_add, map_smul, map_smul]; exact congrArg₂ (· + ·) (congrArg _ hu₁') (congrArg _ hu₂')
  have hγVec_ne : ∀ θ : ℝ, e2ToR2 (γVec θ) ≠ 0 := fun θ h0 => by
    have h1 := hγVec_eval θ
    have hγ0 : γVec θ = 0 := e2ToR2.injective (h0.trans (map_zero e2ToR2).symm)
    have hzero : (0 : EuclideanSpace ℝ (Fin (1 + k + 1))) = Real.cos θ • v₁₀ + Real.sin θ • v₂₀ := by
      rw [← h1, hγ0]; exact (map_zero (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w)).symm
    have hnorm : ‖Real.cos θ • v₁₀ + Real.sin θ • v₂₀‖ ^ 2 = 1 := by
      rw [norm_sq_ortho_pair (rayVec1_norm B z₀) (rayVec2_spec B z₀).2.1 (rayVec2_spec B z₀).2.2.1, Real.cos_sq_add_sin_sq]
    rw [← hzero, norm_zero, zero_pow two_ne_zero] at hnorm; norm_num at hnorm
  let γ : ℝ → UnitTangentBundle2 B.Slab := fun θ => ⟨w, normalizeR2 (e2ToR2 (γVec θ))⟩
  have hγ_cont : Continuous γ := by
    let triv := (unitTangentCore B.Slab).localTriv (achart H2 w)
    have hfib : Continuous (fun u : SmoothSphere 1 => (⟨w, u⟩ : UnitTangentBundle2 B.Slab)) := by
      have h1 : (fun u : SmoothSphere 1 => (⟨w, u⟩ : UnitTangentBundle2 B.Slab)) =
          fun u => triv.toOpenPartialHomeomorph.symm (w, u) := funext fun u => by
        have hmem : (⟨w, u⟩ : UnitTangentBundle2 B.Slab) ∈ triv.toOpenPartialHomeomorph.source := mem_chart_source H2 w
        have hcc : (tangentBundleCore J2 B.Slab).coordChange (achart H2 w) (achart H2 w) w =
            ContinuousLinearMap.id ℝ E2 :=
          ContinuousLinearMap.ext fun v => (tangentBundleCore J2 B.Slab).coordChange_self _ _ (mem_chart_source H2 w) v
        have htr : triv.toOpenPartialHomeomorph ⟨w, u⟩ = (w, u) := Prod.ext rfl (by
          change actUnit ((tangentBundleCore J2 B.Slab).coordChange (achart H2 w) (achart H2 w) w) u = u
          rw [hcc, actUnit_id])
        rw [← htr, triv.toOpenPartialHomeomorph.left_inv hmem]
      rw [h1]
      exact triv.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨mem_chart_source H2 w, mem_univ _⟩
    exact hfib.comp (contMDiffOn_normalizeR2.continuousOn.comp_continuous
      (e2ToR2.continuous.comp ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))) hγVec_ne)
  have hγ_v : ∀ θ : ℝ, rayVec1 B (γ θ) = Real.cos θ • v₁₀ + Real.sin θ • v₂₀ ∧
      rayVec2 B (γ θ) = (-Real.sin θ) • v₁₀ + Real.cos θ • v₂₀ := fun θ => by
    have hsc : e2ToR2.symm (raySphere B (γ θ)).1 = ‖e2ToR2 (γVec θ)‖⁻¹ • γVec θ := by
      change e2ToR2.symm (normalizeR2 (e2ToR2 (γVec θ))).1 = _
      rw [normalizeR2_of_ne_zero (hγVec_ne θ), map_smul, e2ToR2.symm_apply_apply]
    have hraw : rayVec1Raw B (γ θ) = ‖e2ToR2 (γVec θ)‖⁻¹ • (Real.cos θ • v₁₀ + Real.sin θ • v₂₀) := by
      dsimp only [rayVec1Raw]; rw [hsc]
      have hsm : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w (‖e2ToR2 (γVec θ)‖⁻¹ • γVec θ) :
          EuclideanSpace ℝ (Fin (1 + k + 1))) =
          ‖e2ToR2 (γVec θ)‖⁻¹ • (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w (γVec θ) :
            EuclideanSpace ℝ (Fin (1 + k + 1))) :=
        map_smul (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w) _ (γVec θ)
      rw [hsm, hγVec_eval θ]; rfl
    have hunit : ‖Real.cos θ • v₁₀ + Real.sin θ • v₂₀‖ = 1 := by
      have hsq : ‖Real.cos θ • v₁₀ + Real.sin θ • v₂₀‖ ^ 2 = 1 := by
        rw [norm_sq_ortho_pair (rayVec1_norm B z₀) (rayVec2_spec B z₀).2.1 (rayVec2_spec B z₀).2.2.1, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos θ • v₁₀ + Real.sin θ • v₂₀)]
    have hc_pos : 0 < ‖e2ToR2 (γVec θ)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hγVec_ne θ))
    have hv1 : rayVec1 B (γ θ) = Real.cos θ • v₁₀ + Real.sin θ • v₂₀ := by
      dsimp only [rayVec1]
      rw [hraw, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hunit, mul_one, inv_inv, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγVec_ne θ)), one_smul]
    refine ⟨hv1, (rayVec2_unique B (z := γ θ) (Submodule.add_mem _ (Submodule.smul_mem _ _ (rayVec1_mem B z₀))
      (Submodule.smul_mem _ _ (rayVec2_spec B z₀).1)) ?_ ?_ ?_).symm⟩
    · have hsq : ‖(-Real.sin θ) • v₁₀ + Real.cos θ • v₂₀‖ ^ 2 = 1 := by
        rw [norm_sq_ortho_pair (rayVec1_norm B z₀) (rayVec2_spec B z₀).2.1 (rayVec2_spec B z₀).2.2.1, neg_sq, Real.sin_sq_add_cos_sq]
      nlinarith [norm_nonneg ((-Real.sin θ) • v₁₀ + Real.cos θ • v₂₀)]
    · rw [hv1, inner_ortho_pair (rayVec1_norm B z₀) (rayVec2_spec B z₀).2.1 (rayVec2_spec B z₀).2.2.1]; ring
    · rw [hv1, frameMat2_det_linearComb, ← frameMat2_det_eq_repFrame2 B w v₁₀ v₂₀ hp₀, (rayVec2_spec B z₀).2.2.2 p₀ hp₀]
      nlinarith [Real.cos_sq_add_sin_sq θ]
  refine ⟨γ, hγ_cont, fun _ => rfl, fun θ => by dsimp only [γ, γVec]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi],
    hγ_v, fun z hzw => ?_⟩
  have hv1_m : rayVec1 B z ∈ tangentSubspace 2 B.E w.1 := hzw ▸ rayVec1_mem B z
  let c := ⟪v₁₀, rayVec1 B z⟫; let s₁ := ⟪v₂₀, rayVec1 B z⟫
  have hdecomp : rayVec1 B z = c • v₁₀ + s₁ • v₂₀ := by
    obtain ⟨eW, heW, hw_e⟩ := (thetaBordismToOriented2 B).orientAtlas_cover w
    have ⟨_, _, hb₁n, hb₂n, hb12, _, hspan⟩ := gsBasis_spec B heW hw_e
    let b := gsBasis B eW w
    have h1 := hspan v₁₀ (rayVec1_mem B z₀); have h2 := hspan v₂₀ (rayVec2_spec B z₀).1
    have h3 := hspan (rayVec1 B z) hv1_m
    have hcs1 : ⟪b.1, v₁₀⟫ ^ 2 + ⟪b.2, v₁₀⟫ ^ 2 = 1 := by
      have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 ⟪b.1, v₁₀⟫ ⟪b.2, v₁₀⟫
      rw [← h1, rayVec1_norm B z₀, one_pow] at hsq; linarith
    have hcs2 : ⟪b.1, v₂₀⟫ ^ 2 + ⟪b.2, v₂₀⟫ ^ 2 = 1 := by
      have hsq := norm_sq_ortho_pair hb₁n hb₂n hb12 ⟪b.1, v₂₀⟫ ⟪b.2, v₂₀⟫
      rw [← h2, (rayVec2_spec B z₀).2.1, one_pow] at hsq; linarith
    have h12b : ⟪b.1, v₁₀⟫ * ⟪b.1, v₂₀⟫ + ⟪b.2, v₁₀⟫ * ⟪b.2, v₂₀⟫ = 0 := by
      have h0 : ⟪v₁₀, v₂₀⟫ = 0 := (rayVec2_spec B z₀).2.2.1; rw [h1, h2, inner_ortho_pair hb₁n hb₂n hb12] at h0; exact h0
    have ⟨hcol1, hcol2, hcol12⟩ := ortho2_rows hcs1 hcs2 h12b
    have hc_eq : c = ⟪b.1, v₁₀⟫ * ⟪b.1, rayVec1 B z⟫ + ⟪b.2, v₁₀⟫ * ⟪b.2, rayVec1 B z⟫ := by
      dsimp only [c]; conv_lhs => rw [h1, h3]; rw [inner_ortho_pair hb₁n hb₂n hb12]
    have hs_eq : s₁ = ⟪b.1, v₂₀⟫ * ⟪b.1, rayVec1 B z⟫ + ⟪b.2, v₂₀⟫ * ⟪b.2, rayVec1 B z⟫ := by
      dsimp only [s₁]; conv_lhs => rw [h2, h3]; rw [inner_ortho_pair hb₁n hb₂n hb12]
    have hA : c * ⟪b.1, v₁₀⟫ + s₁ * ⟪b.1, v₂₀⟫ = ⟪b.1, rayVec1 B z⟫ := by
      rw [hc_eq, hs_eq]; linear_combination ⟪b.1, rayVec1 B z⟫ * hcol1 + ⟪b.2, rayVec1 B z⟫ * hcol12
    have hB : c * ⟪b.2, v₁₀⟫ + s₁ * ⟪b.2, v₂₀⟫ = ⟪b.2, rayVec1 B z⟫ := by
      rw [hc_eq, hs_eq]; linear_combination ⟪b.1, rayVec1 B z⟫ * hcol12 + ⟪b.2, rayVec1 B z⟫ * hcol2
    calc rayVec1 B z = ⟪b.1, rayVec1 B z⟫ • b.1 + ⟪b.2, rayVec1 B z⟫ • b.2 := h3
      _ = (c * ⟪b.1, v₁₀⟫ + s₁ * ⟪b.1, v₂₀⟫) • b.1 + (c * ⟪b.2, v₁₀⟫ + s₁ * ⟪b.2, v₂₀⟫) • b.2 := by rw [← hA, ← hB]
      _ = c • (⟪b.1, v₁₀⟫ • b.1 + ⟪b.2, v₁₀⟫ • b.2) + s₁ • (⟪b.1, v₂₀⟫ • b.1 + ⟪b.2, v₂₀⟫ • b.2) := by module
      _ = c • v₁₀ + s₁ • v₂₀ := by rw [← h1, ← h2]
  have hcs : c ^ 2 + s₁ ^ 2 = 1 := by
    have hsq := norm_sq_ortho_pair (rayVec1_norm B z₀) (rayVec2_spec B z₀).2.1 (rayVec2_spec B z₀).2.2.1 c s₁
    rw [← hdecomp, rayVec1_norm B z, one_pow] at hsq; linarith
  have ⟨θ₀, hcθ, hsθ⟩ : ∃ θ₀ : ℝ, Real.cos θ₀ = c ∧ Real.sin θ₀ = s₁ := by
    have hcI : c ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    refine ⟨if 0 ≤ s₁ then Real.arccos c else -Real.arccos c, by split_ifs <;> simp [Real.cos_arccos hcI.1 hcI.2], ?_⟩
    split_ifs with hs
    · rw [Real.sin_arccos, show 1 - c ^ 2 = s₁ ^ 2 by linarith, Real.sqrt_sq hs]
    · rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = s₁ ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hs), neg_neg]
  refine ⟨θ₀, ?_⟩
  cases z with | mk w' u' =>
  have hww' : w' = w := hzw; subst w'
  have hv_eq : rayVec1 B (γ θ₀) = rayVec1 B ⟨w, u'⟩ := by rw [(hγ_v θ₀).1, hcθ, hsθ, hdecomp]
  set vA := rayVec1Raw B (γ θ₀); set vB := rayVec1Raw B ⟨w, u'⟩
  have hsc : vA = (‖vA‖ * ‖vB‖⁻¹) • vB := by
    have h1 := congrArg (‖vA‖ • ·) hv_eq; dsimp only [rayVec1] at h1
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (rayVec1_raw_ne B (γ θ₀))), one_smul, smul_smul] at h1
    exact h1
  have hpos : 0 < ‖vA‖ * ‖vB‖⁻¹ :=
    mul_pos (norm_pos_iff.mpr (rayVec1_raw_ne B (γ θ₀))) (inv_pos.mpr (norm_pos_iff.mpr (rayVec1_raw_ne B ⟨w, u'⟩)))
  have he2_eq : e2ToR2.symm (raySphere B (γ θ₀)).1 = (‖vA‖ * ‖vB‖⁻¹) • e2ToR2.symm (u' : SmoothSphere 1).1 :=
    mfderiv_slabE_injective B w (hsc.trans (map_smul (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w) _ _).symm)
  have hu_eq : raySphere B (γ θ₀) = (u' : SmoothSphere 1) := by
    rw [← normalizeR2_unit (raySphere B (γ θ₀)), ← normalizeR2_unit (u' : SmoothSphere 1)]
    have h2 := congrArg e2ToR2 he2_eq
    rw [e2ToR2.apply_symm_apply, map_smul, e2ToR2.apply_symm_apply] at h2
    rw [h2]; exact normalizeR2_smul_pos hpos (ne_zero_of_mem_unit_sphere (u' : SmoothSphere 1))
  exact Bundle.TotalSpace.ext rfl (heq_of_eq hu_eq)

/-- 2D spin structure on `B.Slab` induced by a normal `Spin` bordism `B`. -/
def thetaBordismToSpinStructure2 (B : ThetaBordism hN1 s t) :
    SpinStructure2.{0} (thetaBordismToOriented2 B).W where
  toCover := spinDoubleCoverOfEquivFrame I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
  fiber_connected w := by
    let cov := spinDoubleCoverOfEquivFrame I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
    obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (B.lift.lift w.1)
    let z₀ : UnitTangentBundle2 B.Slab := ⟨w, smoothSphereBasepoint 1⟩
    obtain ⟨h₀, hh₀⟩ := surjective_spinToSO (1 + k + 1) (thetaFrameMap2 B ⟨(z₀, p₀), hp₀⟩)
    obtain ⟨γ, hγ_cont, hγ_proj, hγ_per, hγ_v, hγ_surj⟩ := exists_fiber_ray_loop B w
    have hpγ : ∀ θ : ℝ, Quotient.mk _ p₀ = bordismRayLift B (γ θ) := fun θ => by
      change Quotient.mk _ p₀ = B.lift.lift (γ θ).proj.1; rw [hγ_proj θ]; exact hp₀
    let hCurve : ℝ → SpinGroup (1 + k + 1) := fun θ =>
      h₀ * spinPlanarRot (1 + k + 1) 0 (Fin.last (1 + k)) (zero_ne_last_1k1 k) θ
    have hhCurve_so : ∀ θ : ℝ, spinToSO (1 + k + 1) (hCurve θ) = thetaFrameMap2 B ⟨(γ θ, p₀), hpγ θ⟩ := fun θ =>
      Subtype.ext (by
        dsimp only [hCurve]; rw [map_mul, hh₀, spinToSO_spinPlanarRot]
        change (frameMat2 (rayVec1 B z₀) (rayVec2 B z₀) _) * _ = frameMat2 (rayVec1 B (γ θ)) (rayVec2 B (γ θ)) _
        rw [frameMat2_mul_planarRot_0_last, (hγ_v θ).1, (hγ_v θ).2])
    let σ : ℝ → cov.Total := fun θ =>
      spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
        (γ θ) p₀ (hpγ θ) (hCurve θ) (hhCurve_so θ)
    have hσ_cont : Continuous σ := continuous_spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B)
      (thetaFrameMap2 B) (thetaFrameMap2_equiv B) γ (fun _ => p₀) hCurve hγ_cont continuous_const
      (continuous_const.mul (continuous_spinPlanarRot (1 + k + 1) 0 (Fin.last (1 + k)) (zero_ne_last_1k1 k)))
      hpγ hhCurve_so
    have hrange : Set.range σ = cov.proj ⁻¹' {z : UnitTangentBundle2 B.Slab | z.proj = w} := by
      ext q; constructor
      · rintro ⟨θ, rfl⟩; change (cov.proj (σ θ)).proj = w; rw [spinDoubleCoverMk_proj]; exact hγ_proj θ
      · intro hq; obtain ⟨θ₀, hγz⟩ := hγ_surj (cov.proj q) hq
        have hproj_eq : cov.proj (σ θ₀) = cov.proj q := (spinDoubleCoverMk_proj _ _ _ _ _ _ _ _ _ _).trans hγz
        rcases cov.fiber_two (σ θ₀) q hproj_eq with rfl | rfl
        · exact ⟨θ₀, rfl⟩
        · refine ⟨θ₀ + 2 * Real.pi, ?_⟩
          have hh2pi : hCurve (θ₀ + 2 * Real.pi) = -(hCurve θ₀) := by
            dsimp only [hCurve]
            rw [spinPlanarRot_add, spinPlanarRot_two_pi, ← mul_assoc, ← spin_neg_eq_mul_neg_one]
          rw [spinDoubleCoverMk_deck]
          exact (show ∀ {z₁ z₂} (_ : z₁ = z₂) {hp₁ hp₂} {h₁ h₂} (_ : h₁ = h₂) {hso₁ hso₂},
              spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
                z₁ p₀ hp₁ h₁ hso₁ =
              spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
                z₂ p₀ hp₂ h₂ hso₂ by rintro _ _ rfl _ _ _ _ rfl _ _; rfl) (hγ_per θ₀) hh2pi
    rw [← hrange]; exact isConnected_range hσ_cont

end RayFrame2D

end SymmetryPhysics.Topology.GeometricBordism.Theta
