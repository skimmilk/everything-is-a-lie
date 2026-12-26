/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCylinderBundle
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore

/-!
# Oriented Cylinder and Collar Orientation Lemmas

Constructs diagonal product Jacobian helpers (`prodMapDiag`), the oriented cylinder
`orientedCylinder X` on `X.M × [0, 1]`, and orientation lemmas for cylinder collars,
orientation reversal, and diffeomorphism precomposition (`isOrientPreservingCollar_cylLeftCollar`,
`isOrientReversingCollar_cylRightCollar`, `isOrientCollarSign_reverse`, `isOrientCollarSign_preComp`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Diagonal linear map `(v₁, v₂) ↦ (c₁ • v₁, c₂ • v₂)` on `E2 = ℝ¹ × ℝ¹`. -/
def prodMapDiag (c₁ c₂ : ℝ) : E2 →L[ℝ] E2 :=
  (c₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap
    (c₂ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))

lemma det2_prodMapDiag (c₁ c₂ : ℝ) : det2 (prodMapDiag c₁ c₂) = c₁ * c₂ := by
  simp [det2, prodMapDiag]

lemma actUnit_prodMapDiag (c₁ c₂ : ℝ) (u : SmoothSphere 1) :
    actUnit (prodMapDiag c₁ c₂) u = diagRayAct c₁ c₂ u := by
  unfold actUnit diagRayAct; apply congrArg normalizeR2
  change WithLp.toLp 2 ![((c₁ • (e2ToR2.symm u.1).1) 0), ((c₂ • (e2ToR2.symm u.1).2) 0)] = _
  ext i; fin_cases i <;> rfl

private lemma clm_eq_smul_id_fin1 (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    L = (L (EuclideanSpace.single 0 1) 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext v i; rw [Subsingleton.elim i 0]
  have hv : v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext j; rw [Subsingleton.elim j 0]; simp
  conv_lhs => rw [hv, map_smul]
  simp [mul_comm]

lemma hasFDerivAt_prod_diag {f₁ f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x : E2} {c₁ c₂ : ℝ}
    (h₁ : HasFDerivAt f₁ (c₁ • ContinuousLinearMap.id ℝ _) x.1)
    (h₂ : HasFDerivAt f₂ (c₂ • ContinuousLinearMap.id ℝ _) x.2) :
    HasFDerivAt (fun p : E2 ↦ (f₁ p.1, f₂ p.2)) (prodMapDiag c₁ c₂) x :=
  (h₁.comp x hasFDerivAt_fst).prodMk (h₂.comp x hasFDerivAt_snd)

lemma hasFDerivAt_of_contMDiffOn_1D {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : IsOpen s) (hf : ContMDiffOn (𝓡 1) (𝓡 1) ∞ f s)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ s) :
    HasFDerivAt f ((deriv1 f y) • ContinuousLinearMap.id ℝ _) y := by
  have hd : DifferentiableAt ℝ f y :=
    ((contMDiffOn_iff_contDiffOn.mp hf).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  simpa [deriv1, ← clm_eq_smul_id_fin1 (fderiv ℝ f y)] using hd.hasFDerivAt

lemma fderivWithin_J2_prod_diag {g : E2 → E2} {f₁ f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x : E2} (hx : x ∈ range J2) {c₁ c₂ : ℝ}
    (h₁ : HasFDerivAt f₁ (c₁ • ContinuousLinearMap.id ℝ _) x.1)
    (h₂ : HasFDerivAt f₂ (c₂ • ContinuousLinearMap.id ℝ _) x.2)
    (hfg : g =ᶠ[𝓝[range J2] x] fun p : E2 ↦ (f₁ p.1, f₂ p.2)) :
    fderivWithin ℝ g (range J2) x = prodMapDiag c₁ c₂ :=
  ((hasFDerivAt_prod_diag h₁ h₂).hasFDerivWithinAt.congr_of_eventuallyEq hfg (hfg.self_of_nhdsWithin hx)).fderivWithin
    (J2.uniqueDiffOn x hx)

lemma iccLeftChart_mem_atlas' :
    IccLeftChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num)] at h

lemma iccRightChart_mem_atlas' :
    IccRightChart (0 : ℝ) 1 ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by
  have h := chart_mem_atlas (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)
  rwa [Icc_chartedSpaceChartAt_of_top_le (show (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) by norm_num)] at h

lemma hasFDerivAt_neg_fin1 (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -w)
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).neg
  have hL : -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext v i; simp
  rwa [hL] at h

lemma hasFDerivAt_one_sub_fin1 (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - a • w)
      ((-a) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) y).sub
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a)
  have hL : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) -
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      (-a) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext v i; simp
  rwa [hL] at h

lemma hasFDerivAt_smul_fin1 (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ a • w)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
  (hasFDerivAt_id (𝕜 := ℝ) y).const_smul a

lemma deriv1_chartTrans_contMDiff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source :=
  (contMDiffOn_of_mem_maximalAtlas he₂).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono inter_subset_left) fun _ h ↦ h.2

lemma deriv1_chartTrans_ne_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ (e₁.symm.trans e₂).source) :
    deriv1 (e₁.symm.trans e₂) y ≠ 0 := by
  have hy1 : y ∈ e₁.target := hy.1
  have hy2_src : e₁.symm y ∈ e₂.source := hy.2
  have h12 := hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source (deriv1_chartTrans_contMDiff he₁ he₂) hy
  have hy2 : (e₁.symm.trans e₂) y ∈ (e₂.symm.trans e₁).source :=
    ⟨e₂.map_source hy2_src, by change e₂.symm (e₂ (e₁.symm y)) ∈ e₁.source; rw [e₂.left_inv hy2_src]; exact e₁.map_target hy1⟩
  have h21 := hasFDerivAt_of_contMDiffOn_1D (e₂.symm.trans e₁).open_source (deriv1_chartTrans_contMDiff he₂ he₁) hy2
  have hcomp : id =ᶠ[𝓝 y] ((e₂.symm.trans e₁) ∘ (e₁.symm.trans e₂)) := by
    filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hy] with z hz
    have hz1 : z ∈ e₁.target := hz.1; have hz2 : e₁.symm z ∈ e₂.source := hz.2
    change z = e₁ (e₂.symm (e₂ (e₁.symm z))); rw [e₂.left_inv hz2, e₁.right_inv hz1]
  have hid := (h21.comp y h12).congr_of_eventuallyEq hcomp
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
    L (EuclideanSpace.single 0 1) 0) (hid.unique (hasFDerivAt_id y))
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true] at heq
  intro h0; rw [h0] at heq; norm_num at heq

lemma J2_symm_eq_of_mem_range {x : E2} (hx : x ∈ range J2) :
    (J2.symm x).1 = x.1 ∧ (J2.symm x).2.1 = x.2 ∧ 0 ≤ x.2 0 := by
  rcases hx with ⟨⟨a, b⟩, rfl⟩
  refine ⟨rfl, ?_, b.2⟩
  ext i; rw [Subsingleton.elim i 0]; change max (b.1 0) 0 = b.1 0; exact max_eq_left b.2

/-- Oriented cylinder `X.M × [0, 1]` with positive atlas `{e × IccLeftChart} ∪ {(negChart e) × IccRightChart}`. -/
def orientedCylinder (X : OrientedSmoothManifold1.{u}) : OrientedSmoothManifold2.{u} where
  W := X.M × Icc (0 : ℝ) 1
  orientAtlas :=
    {φ | ∃ e ∈ X.orientAtlas, φ = e.prod (IccLeftChart (0 : ℝ) 1)} ∪
    {φ | ∃ e ∈ X.orientAtlas, φ = (OrientedSmoothManifold1.negChart e).prod (IccRightChart (0 : ℝ) 1)}
  orientAtlas_subset := by
    rintro φ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact IsManifold.mem_maximalAtlas_prod (X.orientAtlas_subset he)
        (IsManifold.subset_maximalAtlas iccLeftChart_mem_atlas')
    · exact IsManifold.mem_maximalAtlas_prod (X.reverse.orientAtlas_subset ⟨e, he, rfl⟩)
        (IsManifold.subset_maximalAtlas iccRightChart_mem_atlas')
  orientAtlas_cover := fun ⟨x, r⟩ ↦ by
    obtain ⟨e, he, hx⟩ := X.orientAtlas_cover x
    by_cases hr : (r : ℝ) < 1
    · exact ⟨e.prod (IccLeftChart (0 : ℝ) 1), Or.inl ⟨e, he, rfl⟩, hx, hr⟩
    · exact ⟨(OrientedSmoothManifold1.negChart e).prod (IccRightChart (0 : ℝ) 1), Or.inr ⟨e, he, rfl⟩,
        hx, by change (0 : ℝ) < r.1; linarith⟩
  orientAtlas_pos := by
    rintro φ₁ hφ₁ φ₂ hφ₂ x ⟨hsrc, hrg⟩
    obtain ⟨hx1, hx2, hx0⟩ := J2_symm_eq_of_mem_range hrg
    have hO : IsOpen {p : E2 | p.2 0 < 1} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const
    rcases hφ₁ with ⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
    rcases hφ₂ with ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · have hy : x.1 ∈ (e₁.symm.trans e₂).source := ⟨hx1 ▸ hsrc.1.1, hx1 ▸ hsrc.2.1⟩
      have h1 := hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source
        (deriv1_chartTrans_contMDiff (X.orientAtlas_subset he₁) (X.orientAtlas_subset he₂)) hy
      have hfg : (J2 ∘ ((e₁.prod (IccLeftChart (0 : ℝ) 1)).symm.trans (e₂.prod (IccLeftChart (0 : ℝ) 1))) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          fun p : E2 ↦ ((e₁.symm.trans e₂) p.1, (1 : ℝ) • p.2) := by
        have hlt : x.2 0 < 1 := by
          have h : (J2.symm x).2.1 0 < 1 - 0 := hsrc.1.2; rw [hx2, sub_zero] at h; exact h
        filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
        obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        refine Prod.ext (congrArg (e₁.symm.trans e₂) hp1) ?_
        ext i; rw [Subsingleton.elim i 0]
        change min ((J2.symm p).2.1 0 + 0) 1 - 0 = 1 * p.2 0
        rw [hp2, add_zero, min_eq_left hp_lt.le, sub_zero, one_mul]
      rw [fderivWithin_J2_prod_diag hrg h1 (hasFDerivAt_smul_fin1 1 x.2) hfg, det2_prodMapDiag, mul_one]
      exact X.orientAtlas_pos e₁ he₁ e₂ he₂ x.1 hy
    · have hy : x.1 ∈ (e₁.symm.trans e₂).source := ⟨hx1 ▸ hsrc.1.1, hx1 ▸ hsrc.2.1⟩
      have h1 := (hasFDerivAt_neg_fin1 _).comp x.1 (hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source
        (deriv1_chartTrans_contMDiff (X.orientAtlas_subset he₁) (X.orientAtlas_subset he₂)) hy)
      have hL : ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (deriv1 (e₁.symm.trans e₂) x.1 • ContinuousLinearMap.id ℝ _) =
          (-(deriv1 (e₁.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _ := by ext v i; simp
      have h1' : HasFDerivAt (fun w ↦ -((e₁.symm.trans e₂) w))
          ((-(deriv1 (e₁.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _) x.1 := hL ▸ h1
      have hfg : (J2 ∘ ((e₁.prod (IccLeftChart (0 : ℝ) 1)).symm.trans ((OrientedSmoothManifold1.negChart e₂).prod (IccRightChart (0 : ℝ) 1))) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          fun p : E2 ↦ (-((e₁.symm.trans e₂) p.1), EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (1 : ℝ) • p.2) := by
        have hlt : x.2 0 < 1 := by
          have h : (J2.symm x).2.1 0 < 1 - 0 := hsrc.1.2; rw [hx2, sub_zero] at h; exact h
        filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
        obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        refine Prod.ext (congrArg (fun w ↦ -((e₁.symm.trans e₂) w)) hp1) ?_
        ext i; rw [Subsingleton.elim i 0]
        change 1 - min ((J2.symm p).2.1 0 + 0) 1 = 1 - 1 * p.2 0
        rw [hp2, add_zero, min_eq_left hp_lt.le, one_mul]
      rw [fderivWithin_J2_prod_diag hrg h1' (hasFDerivAt_one_sub_fin1 1 x.2) hfg, det2_prodMapDiag]
      have hpos := X.orientAtlas_pos e₁ he₁ e₂ he₂ x.1 hy; linarith
    · have hy : -x.1 ∈ (e₁.symm.trans e₂).source :=
        ⟨by have h : (J2.symm x).1 ∈ (OrientedSmoothManifold1.negChart e₁).target := hsrc.1.1
            rw [hx1] at h; exact h,
         by have h : (OrientedSmoothManifold1.negChart e₁).symm (J2.symm x).1 ∈ e₂.source := hsrc.2.1
            rw [hx1] at h; exact h⟩
      have h1 := (hasFDerivAt_of_contMDiffOn_1D (e₁.symm.trans e₂).open_source
        (deriv1_chartTrans_contMDiff (X.orientAtlas_subset he₁) (X.orientAtlas_subset he₂)) hy).comp x.1 (hasFDerivAt_neg_fin1 x.1)
      have hL : (deriv1 (e₁.symm.trans e₂) (-x.1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
          ((-1 : ℝ) • ContinuousLinearMap.id ℝ _) =
          (-(deriv1 (e₁.symm.trans e₂) (-x.1))) • ContinuousLinearMap.id ℝ _ := by ext v i; simp
      have h1' : HasFDerivAt (fun w ↦ (e₁.symm.trans e₂) (-w))
          ((-(deriv1 (e₁.symm.trans e₂) (-x.1))) • ContinuousLinearMap.id ℝ _) x.1 := hL ▸ h1
      have hfg : (J2 ∘ (((OrientedSmoothManifold1.negChart e₁).prod (IccRightChart (0 : ℝ) 1)).symm.trans (e₂.prod (IccLeftChart (0 : ℝ) 1))) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          fun p : E2 ↦ ((e₁.symm.trans e₂) (-p.1), EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (1 : ℝ) • p.2) := by
        have hlt : x.2 0 < 1 := by
          have h : (J2.symm x).2.1 0 < 1 - 0 := hsrc.1.2; rw [hx2, sub_zero] at h; exact h
        filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
        obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        have hp_lt' : p.2 0 < 1 := hp_lt
        refine Prod.ext (congrArg (fun w ↦ (e₁.symm.trans e₂) (-w)) hp1) ?_
        ext i; rw [Subsingleton.elim i 0]
        change max (1 - (J2.symm p).2.1 0) 0 - 0 = 1 - 1 * p.2 0
        rw [hp2, max_eq_left (by linarith), sub_zero, one_mul]
      rw [fderivWithin_J2_prod_diag hrg h1' (hasFDerivAt_one_sub_fin1 1 x.2) hfg, det2_prodMapDiag]
      have hpos := X.orientAtlas_pos e₁ he₁ e₂ he₂ (-x.1) hy; linarith
    · have hy : x.1 ∈ ((OrientedSmoothManifold1.negChart e₁).symm.trans (OrientedSmoothManifold1.negChart e₂)).source :=
        ⟨hx1 ▸ hsrc.1.1, hx1 ▸ hsrc.2.1⟩
      have hne₁ : OrientedSmoothManifold1.negChart e₁ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ X.M :=
        X.reverse.orientAtlas_subset ⟨e₁, he₁, rfl⟩
      have hne₂ : OrientedSmoothManifold1.negChart e₂ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ X.M :=
        X.reverse.orientAtlas_subset ⟨e₂, he₂, rfl⟩
      have h1 := hasFDerivAt_of_contMDiffOn_1D
        ((OrientedSmoothManifold1.negChart e₁).symm.trans (OrientedSmoothManifold1.negChart e₂)).open_source
        (deriv1_chartTrans_contMDiff hne₁ hne₂) hy
      have hfg : (J2 ∘ (((OrientedSmoothManifold1.negChart e₁).prod (IccRightChart (0 : ℝ) 1)).symm.trans
          ((OrientedSmoothManifold1.negChart e₂).prod (IccRightChart (0 : ℝ) 1))) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          fun p : E2 ↦ (((OrientedSmoothManifold1.negChart e₁).symm.trans (OrientedSmoothManifold1.negChart e₂)) p.1, (1 : ℝ) • p.2) := by
        have hlt : x.2 0 < 1 := by
          have h : (J2.symm x).2.1 0 < 1 - 0 := hsrc.1.2; rw [hx2, sub_zero] at h; exact h
        filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt)] with p ⟨hp_rg, hp_lt⟩
        obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        have hp_lt' : p.2 0 < 1 := hp_lt
        refine Prod.ext (congrArg ((OrientedSmoothManifold1.negChart e₁).symm.trans (OrientedSmoothManifold1.negChart e₂)) hp1) ?_
        ext i; rw [Subsingleton.elim i 0]
        change 1 - max (1 - (J2.symm p).2.1 0) 0 = 1 * p.2 0
        rw [hp2, max_eq_left (by linarith)]; ring
      rw [fderivWithin_J2_prod_diag hrg h1 (hasFDerivAt_smul_fin1 1 x.2) hfg, det2_prodMapDiag, mul_one]
      exact X.reverse.orientAtlas_pos _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ x.1 hy

lemma isOrientPreservingCollar_cylLeftCollar (X : OrientedSmoothManifold1.{u}) :
    OrientedSmoothManifold2.IsOrientPreservingCollar X (orientedCylinder X) (cylLeftCollar (𝓡 1) ∞ X.M) := by
  intro eM heM eW heW x ⟨⟨hx1, hx2⟩, hrg⟩ hmem hw
  let c : BoundaryCollar (𝓡 1) ∞ X.M (orientedCylinder X).W := cylLeftCollar (𝓡 1) ∞ X.M
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hrg
  have hlt1 : x.2 0 < 1 := by have h : (J2.symm x).2.1 0 < 1 := hmem; rwa [hxr2] at h
  have hO : IsOpen {p : E2 | p.2 0 < 1} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const
  rcases heW with ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
  · have hy : x.1 ∈ (eM.symm.trans e₂).source := ⟨hxr1 ▸ hx1.1, by have h : eM.symm (J2.symm x).1 ∈ e₂.source := hw.1; rwa [hxr1] at h⟩
    have h1 := hasFDerivAt_of_contMDiffOn_1D (eM.symm.trans e₂).open_source
      (deriv1_chartTrans_contMDiff (X.orientAtlas_subset heM) (X.orientAtlas_subset he₂)) hy
    have hfg : OrientedSmoothManifold2.collarChartMap c eM (e₂.prod (IccLeftChart 0 1)) (c.val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        fun p : E2 ↦ ((eM.symm.trans e₂) p.1, (2⁻¹ : ℝ) • p.2) := by
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt1)] with p ⟨hp_rg, hp_lt⟩
      obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
      have hpm : ((eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm p)) ∈ collarDomain X.M := by
        change (J2.symm p).2.1 0 < 1; rwa [hp2]
      dsimp only [OrientedSmoothManifold2.collarChartMap, comp_apply]
      rw [c.extendVal_of_lt _ hpm]
      refine Prod.ext (congrArg (eM.symm.trans e₂) hp1) ?_
      ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 / 2 - 0 = 2⁻¹ * p.2 0; rw [hp2]; ring
    change 0 < 1 * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM _ (c.val ⟨_, hmem⟩)) (range J2) x)
    rw [fderivWithin_J2_prod_diag hrg h1 (hasFDerivAt_smul_fin1 (2⁻¹) x.2) hfg, det2_prodMapDiag, one_mul]
    exact mul_pos (X.orientAtlas_pos eM heM e₂ he₂ x.1 hy) (by norm_num)
  · have hy : x.1 ∈ (eM.symm.trans e₂).source := ⟨hxr1 ▸ hx1.1, by have h : eM.symm (J2.symm x).1 ∈ e₂.source := hw.1; rwa [hxr1] at h⟩
    have h1 := (hasFDerivAt_neg_fin1 _).comp x.1 (hasFDerivAt_of_contMDiffOn_1D (eM.symm.trans e₂).open_source
      (deriv1_chartTrans_contMDiff (X.orientAtlas_subset heM) (X.orientAtlas_subset he₂)) hy)
    have hL : ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (deriv1 (eM.symm.trans e₂) x.1 • ContinuousLinearMap.id ℝ _) =
        (-(deriv1 (eM.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _ := by ext v i; simp
    have h1' : HasFDerivAt (fun w ↦ -((eM.symm.trans e₂) w))
        ((-(deriv1 (eM.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _) x.1 := hL ▸ h1
    have hfg : OrientedSmoothManifold2.collarChartMap c eM
        ((OrientedSmoothManifold1.negChart e₂).prod (IccRightChart 0 1)) (c.val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        fun p : E2 ↦ (-((eM.symm.trans e₂) p.1), EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (2⁻¹ : ℝ) • p.2) := by
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt1)] with p ⟨hp_rg, hp_lt⟩
      obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
      have hpm : ((eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm p)) ∈ collarDomain X.M := by
        change (J2.symm p).2.1 0 < 1; rwa [hp2]
      dsimp only [OrientedSmoothManifold2.collarChartMap, comp_apply]
      rw [c.extendVal_of_lt _ hpm]
      refine Prod.ext (congrArg (fun w ↦ -((eM.symm.trans e₂) w)) hp1) ?_
      ext i; rw [Subsingleton.elim i 0]; change 1 - (J2.symm p).2.1 0 / 2 = 1 - 2⁻¹ * p.2 0; rw [hp2]; ring
    change 0 < 1 * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM _ (c.val ⟨_, hmem⟩)) (range J2) x)
    rw [fderivWithin_J2_prod_diag hrg h1' (hasFDerivAt_one_sub_fin1 (2⁻¹) x.2) hfg, det2_prodMapDiag, one_mul]
    have hpos := X.orientAtlas_pos eM heM e₂ he₂ x.1 hy; linarith

lemma isOrientReversingCollar_cylRightCollar (X : OrientedSmoothManifold1.{u}) :
    OrientedSmoothManifold2.IsOrientReversingCollar X (orientedCylinder X) (cylRightCollar (𝓡 1) ∞ X.M) := by
  intro eM heM eW heW x ⟨⟨hx1, hx2⟩, hrg⟩ hmem hw
  let c : BoundaryCollar (𝓡 1) ∞ X.M (orientedCylinder X).W := cylRightCollar (𝓡 1) ∞ X.M
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hrg
  have hlt1 : x.2 0 < 1 := by have h : (J2.symm x).2.1 0 < 1 := hmem; rwa [hxr2] at h
  have hO : IsOpen {p : E2 | p.2 0 < 1} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const
  rcases heW with ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
  · have hy : x.1 ∈ (eM.symm.trans e₂).source := ⟨hxr1 ▸ hx1.1, by have h : eM.symm (J2.symm x).1 ∈ e₂.source := hw.1; rwa [hxr1] at h⟩
    have h1 := hasFDerivAt_of_contMDiffOn_1D (eM.symm.trans e₂).open_source
      (deriv1_chartTrans_contMDiff (X.orientAtlas_subset heM) (X.orientAtlas_subset he₂)) hy
    have hfg : OrientedSmoothManifold2.collarChartMap c eM (e₂.prod (IccLeftChart 0 1)) (c.val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        fun p : E2 ↦ ((eM.symm.trans e₂) p.1, EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (2⁻¹ : ℝ) • p.2) := by
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt1)] with p ⟨hp_rg, hp_lt⟩
      obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
      have hpm : ((eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm p)) ∈ collarDomain X.M := by
        change (J2.symm p).2.1 0 < 1; rwa [hp2]
      dsimp only [OrientedSmoothManifold2.collarChartMap, comp_apply]
      rw [c.extendVal_of_lt _ hpm]
      refine Prod.ext (congrArg (eM.symm.trans e₂) hp1) ?_
      ext i; rw [Subsingleton.elim i 0]; change (1 - (J2.symm p).2.1 0 / 2) - 0 = 1 - 2⁻¹ * p.2 0; rw [hp2]; ring
    change 0 < -1 * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM _ (c.val ⟨_, hmem⟩)) (range J2) x)
    rw [fderivWithin_J2_prod_diag hrg h1 (hasFDerivAt_one_sub_fin1 (2⁻¹) x.2) hfg, det2_prodMapDiag]
    have hpos := X.orientAtlas_pos eM heM e₂ he₂ x.1 hy; linarith
  · have hy : x.1 ∈ (eM.symm.trans e₂).source := ⟨hxr1 ▸ hx1.1, by have h : eM.symm (J2.symm x).1 ∈ e₂.source := hw.1; rwa [hxr1] at h⟩
    have h1 := (hasFDerivAt_neg_fin1 _).comp x.1 (hasFDerivAt_of_contMDiffOn_1D (eM.symm.trans e₂).open_source
      (deriv1_chartTrans_contMDiff (X.orientAtlas_subset heM) (X.orientAtlas_subset he₂)) hy)
    have hL : ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (deriv1 (eM.symm.trans e₂) x.1 • ContinuousLinearMap.id ℝ _) =
        (-(deriv1 (eM.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _ := by ext v i; simp
    have h1' : HasFDerivAt (fun w ↦ -((eM.symm.trans e₂) w))
        ((-(deriv1 (eM.symm.trans e₂) x.1)) • ContinuousLinearMap.id ℝ _) x.1 := hL ▸ h1
    have hfg : OrientedSmoothManifold2.collarChartMap c eM
        ((OrientedSmoothManifold1.negChart e₂).prod (IccRightChart 0 1)) (c.val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        fun p : E2 ↦ (-((eM.symm.trans e₂) p.1), (2⁻¹ : ℝ) • p.2) := by
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hlt1)] with p ⟨hp_rg, hp_lt⟩
      obtain ⟨hp1, hp2, _⟩ := J2_symm_eq_of_mem_range hp_rg
      have hpm : ((eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm p)) ∈ collarDomain X.M := by
        change (J2.symm p).2.1 0 < 1; rwa [hp2]
      dsimp only [OrientedSmoothManifold2.collarChartMap, comp_apply]
      rw [c.extendVal_of_lt _ hpm]
      refine Prod.ext (congrArg (fun w ↦ -((eM.symm.trans e₂) w)) hp1) ?_
      ext i; rw [Subsingleton.elim i 0]; change 1 - (1 - (J2.symm p).2.1 0 / 2) = 2⁻¹ * p.2 0; rw [hp2]; ring
    change 0 < -1 * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM _ (c.val ⟨_, hmem⟩)) (range J2) x)
    rw [fderivWithin_J2_prod_diag hrg h1' (hasFDerivAt_smul_fin1 (2⁻¹) x.2) hfg, det2_prodMapDiag]
    have hpos := X.orientAtlas_pos eM heM e₂ he₂ x.1 hy; linarith

/-- Reversing the boundary 1-manifold flips the collar orientation sign. -/
lemma isOrientCollarSign_reverse {s : ℝ} {X : OrientedSmoothManifold1.{u}} {Y : OrientedSmoothManifold2.{u}}
    {c : BoundaryCollar (𝓡 1) ∞ X.M Y.W} (hc : OrientedSmoothManifold2.IsOrientCollarSign s X Y c) :
    OrientedSmoothManifold2.IsOrientCollarSign (-s) X.reverse Y c := by
  rintro _ ⟨eM, heM, rfl⟩ eW heW x ⟨⟨hx1, hx2⟩, hrg⟩ hmem hw
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hrg
  let x' : E2 := (-x.1, x.2)
  have hrg' : x' ∈ range J2 := ⟨(-x.1, (J2.symm x).2), Prod.ext rfl hxr2⟩
  have hmem' : (eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x') ∈ collarDomain X.M := hmem
  have hpos := hc eM heM eW heW x' ⟨⟨⟨by simpa [OrientedSmoothManifold1.negChart, hxr1] using hx1.1, mem_univ _⟩, hmem'⟩, hrg'⟩ hmem' hw
  let w₀ := c.val ⟨_, hmem⟩
  have hw₀ : c.val ⟨(eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x'), hmem'⟩ = w₀ := by
    apply congrArg c.val; apply Subtype.ext
    refine Prod.ext (by change eM.symm (J2.symm x').1 = eM.symm (-(J2.symm x).1); rw [hxr1]; rfl) ?_
    ext i; rw [Subsingleton.elim i 0]
    have hx'2 : (J2.symm x').2.1 = x.2 := (J2_symm_eq_of_mem_range hrg').2.1
    change (J2.symm x').2.1 0 = (J2.symm x).2.1 0; rw [hx'2, hxr2]
  rw [hw₀] at hpos
  let g := OrientedSmoothManifold2.collarChartMap c eM eW w₀
  let φ : E2 → E2 := fun p ↦ (-p.1, p.2)
  have hEq : OrientedSmoothManifold2.collarChartMap c (OrientedSmoothManifold1.negChart eM) eW w₀ = g ∘ φ := by
    ext p : 1; rfl
  have hg_diff : DifferentiableWithinAt ℝ g (range J2) x' := by
    let eP : OpenPartialHomeomorph (X.M × EuclideanHalfSpace 1) H2 :=
      eM.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
    have heP : eP ∈ IsManifold.maximalAtlas J2 ∞ (X.M × EuclideanHalfSpace 1) :=
      IsManifold.mem_maximalAtlas_prod (X.orientAtlas_subset heM)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
    let U : Set (X.M × EuclideanHalfSpace 1) := eP.source ∩ (collarDomain X.M ∩ c.extendVal w₀ ⁻¹' eW.source)
    have hcd : ContDiffOn ℝ ∞ g (eP.extend J2 '' U) :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (f := c.extendVal w₀) (e := eP) (e' := eW) heP (Y.orientAtlas_subset heW)
        inter_subset_left fun _ h ↦ h.2.2).mp
        ((c.contMDiffOn_extendVal w₀).mono fun _ h ↦ h.2.1)
    have hUo : IsOpen U := eP.open_source.inter
      ((c.contMDiffOn_extendVal w₀).continuousOn.isOpen_inter_preimage (isOpen_collarDomain X.M) eW.open_source)
    have hpU : eP.symm (J2.symm x') ∈ U :=
      ⟨eP.map_target ⟨by simpa [OrientedSmoothManifold1.negChart, hxr1] using hx1.1, mem_univ _⟩, hmem',
        by change c.extendVal w₀ _ ∈ eW.source; rw [c.extendVal_of_lt _ hmem', hw₀]; exact hw⟩
    have hx'm : x' ∈ eP.extend J2 '' U := ⟨eP.symm (J2.symm x'), hpU, by
      change J2 (eP (eP.symm (J2.symm x'))) = x'; rw [eP.right_inv ⟨by simpa [OrientedSmoothManifold1.negChart, hxr1] using hx1.1, mem_univ _⟩,
        J2.right_inv (J2.range_eq_target ▸ hrg')]⟩
    have hnb : eP.extend J2 '' U ∈ 𝓝[range J2] x' := by
      have hopen : IsOpen (J2.symm ⁻¹' (eP.target ∩ eP.symm ⁻¹' U)) :=
        (eP.continuousOn_invFun.isOpen_inter_preimage eP.open_target hUo).preimage J2.continuous_symm
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds
        ⟨⟨by simpa [OrientedSmoothManifold1.negChart, hxr1] using hx1.1, mem_univ _⟩, hpU⟩)) ?_
      rintro q ⟨hq_rg, hq1, hq2⟩; exact ⟨eP.symm (J2.symm q), hq2, by
        change J2 (eP (eP.symm (J2.symm q))) = q; rw [eP.right_inv hq1, J2.right_inv (J2.range_eq_target ▸ hq_rg)]⟩
    exact (hcd.differentiableOn (by simp) x' hx'm).mono_of_mem_nhdsWithin hnb
  have hφ : HasFDerivWithinAt φ (prodMapDiag (-1) 1) (range J2) x := by
    simpa [φ] using (hasFDerivAt_prod_diag (hasFDerivAt_neg_fin1 x.1) (hasFDerivAt_smul_fin1 1 x.2)).hasFDerivWithinAt (s := range J2)
  have hmaps : MapsTo φ (range J2) (range J2) := by rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨(-a, b), rfl⟩
  change 0 < -s * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c (OrientedSmoothManifold1.negChart eM) eW w₀) (range J2) x)
  rw [hEq, (hg_diff.hasFDerivWithinAt.comp x hφ hmaps).fderivWithin (J2.uniqueDiffOn x hrg),
    det2_comp, det2_prodMapDiag]; linarith

/-- Precomposing a boundary collar with an oriented 1D diffeomorphism multiplies its sign accordingly. -/
lemma isOrientCollarSign_preComp {s ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {X' X : OrientedSmoothManifold1.{u}} {Y : OrientedSmoothManifold2.{u}}
    {c : BoundaryCollar (𝓡 1) ∞ X.M Y.W} (hc : OrientedSmoothManifold2.IsOrientCollarSign s X Y c)
    (φ : Diffeomorph (𝓡 1) (𝓡 1) X'.M X.M ∞)
    (hφ : ∀ e₁ ∈ X'.orientAtlas, ∀ e₂ ∈ X.orientAtlas,
      ∀ y ∈ e₁.target, e₁.symm y ∈ φ ⁻¹' e₂.source → 0 < ε * deriv1 (e₂ ∘ φ ∘ e₁.symm) y) :
    OrientedSmoothManifold2.IsOrientCollarSign (ε * s) X' Y (c.preComp φ) := by
  intro e₁ he₁ eW heW x ⟨⟨hx1, hx2⟩, hrg⟩ hmem hw
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hrg
  let x'M : X'.M := e₁.symm (J2.symm x).1
  obtain ⟨e₂, he₂, hφm⟩ := X.orientAtlas_cover (φ x'M)
  let x₂ : E2 := (e₂ (φ x'M), x.2)
  have hrg₂ : x₂ ∈ range J2 := ⟨(e₂ (φ x'M), (J2.symm x).2), Prod.ext rfl hxr2⟩
  have hmem₂ : (e₂.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x₂) ∈ collarDomain X.M := hmem
  let w₀ := (c.preComp φ).val ⟨_, hmem⟩
  have hw₀ : c.val ⟨(e₂.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x₂), hmem₂⟩ = w₀ := by
    apply congrArg c.val; apply Subtype.ext
    refine Prod.ext (e₂.left_inv hφm) ?_
    ext i; rw [Subsingleton.elim i 0]
    have hx₂2 : (J2.symm x₂).2.1 = x.2 := (J2_symm_eq_of_mem_range hrg₂).2.1
    change (J2.symm x₂).2.1 0 = (J2.symm x).2.1 0; rw [hx₂2, hxr2]
  have hpos := hc e₂ he₂ eW heW x₂ ⟨⟨⟨e₂.map_source hφm, mem_univ _⟩, hmem₂⟩, hrg₂⟩ hmem₂ (hw₀.symm ▸ hw)
  rw [hw₀] at hpos
  let g := OrientedSmoothManifold2.collarChartMap c e₂ eW w₀
  let ψ : E2 → E2 := fun p ↦ (e₂ (φ (e₁.symm p.1)), p.2)
  have hψ1 : HasFDerivAt (e₂ ∘ φ ∘ e₁.symm) ((deriv1 (e₂ ∘ φ ∘ e₁.symm) x.1) • ContinuousLinearMap.id ℝ _) x.1 := by
    have hU : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) :=
      e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target (e₂.open_source.preimage φ.continuous)
    have hmd : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e₂ ∘ φ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) :=
      (contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he₂)).comp
        (φ.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas (X'.orientAtlas_subset he₁)).mono inter_subset_left))
        fun _ h ↦ h.2
    exact hasFDerivAt_of_contMDiffOn_1D hU hmd ⟨hxr1 ▸ hx1.1, by simpa [x'M, hxr1] using hφm⟩
  have hg_diff : DifferentiableWithinAt ℝ g (range J2) x₂ := by
    let eP : OpenPartialHomeomorph (X.M × EuclideanHalfSpace 1) H2 :=
      e₂.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
    have heP : eP ∈ IsManifold.maximalAtlas J2 ∞ (X.M × EuclideanHalfSpace 1) :=
      IsManifold.mem_maximalAtlas_prod (X.orientAtlas_subset he₂)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
    let U : Set (X.M × EuclideanHalfSpace 1) := eP.source ∩ (collarDomain X.M ∩ c.extendVal w₀ ⁻¹' eW.source)
    have hcd : ContDiffOn ℝ ∞ g (eP.extend J2 '' U) :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (f := c.extendVal w₀) (e := eP) (e' := eW) heP (Y.orientAtlas_subset heW)
        inter_subset_left fun _ h ↦ h.2.2).mp
        ((c.contMDiffOn_extendVal w₀).mono fun _ h ↦ h.2.1)
    have hUo : IsOpen U := eP.open_source.inter
      ((c.contMDiffOn_extendVal w₀).continuousOn.isOpen_inter_preimage (isOpen_collarDomain X.M) eW.open_source)
    have hpU : eP.symm (J2.symm x₂) ∈ U :=
      ⟨eP.map_target ⟨e₂.map_source hφm, mem_univ _⟩, hmem₂,
        by change c.extendVal w₀ _ ∈ eW.source; rw [c.extendVal_of_lt _ hmem₂, hw₀]; exact hw⟩
    have hx₂m : x₂ ∈ eP.extend J2 '' U := ⟨eP.symm (J2.symm x₂), hpU, by
      change J2 (eP (eP.symm (J2.symm x₂))) = x₂; rw [eP.right_inv ⟨e₂.map_source hφm, mem_univ _⟩,
        J2.right_inv (J2.range_eq_target ▸ hrg₂)]⟩
    have hnb : eP.extend J2 '' U ∈ 𝓝[range J2] x₂ := by
      have hopen : IsOpen (J2.symm ⁻¹' (eP.target ∩ eP.symm ⁻¹' U)) :=
        (eP.continuousOn_invFun.isOpen_inter_preimage eP.open_target hUo).preimage J2.continuous_symm
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨⟨e₂.map_source hφm, mem_univ _⟩, hpU⟩)) ?_
      rintro q ⟨hq_rg, hq1, hq2⟩; exact ⟨eP.symm (J2.symm q), hq2, by
        change J2 (eP (eP.symm (J2.symm q))) = q; rw [eP.right_inv hq1, J2.right_inv (J2.range_eq_target ▸ hq_rg)]⟩
    exact (hcd.differentiableOn (by simp) x₂ hx₂m).mono_of_mem_nhdsWithin hnb
  have hcongr : OrientedSmoothManifold2.collarChartMap (c.preComp φ) e₁ eW w₀ =ᶠ[𝓝[range J2] x] g ∘ ψ := by
    have hO1 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) :=
      e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target (e₂.open_source.preimage φ.continuous)
    have hO2 : IsOpen {p : E2 | p.2 0 < 1} := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const
    have hlt1 : x.2 0 < 1 := by have h : (J2.symm x).2.1 0 < 1 := hmem; rwa [hxr2] at h
    filter_upwards [inter_mem_nhdsWithin _ ((hO1.preimage continuous_fst).inter hO2 |>.mem_nhds
      ⟨⟨hxr1 ▸ hx1.1, by simpa [x'M, hxr1] using hφm⟩, hlt1⟩)] with p ⟨hp_rg, hp1, hp_lt⟩
    obtain ⟨hpr1, hpr2, _⟩ := J2_symm_eq_of_mem_range hp_rg
    have hψrg : ψ p ∈ range J2 := ⟨(e₂ (φ (e₁.symm p.1)), (J2.symm p).2), Prod.ext rfl hpr2⟩
    have hψr : (J2.symm (ψ p)).2.1 = p.2 := (J2_symm_eq_of_mem_range hψrg).2.1
    have hpm1 : (e₁.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm p) ∈ collarDomain X'.M := by
      change (J2.symm p).2.1 0 < 1; rwa [hpr2]
    have hpm2 : (e₂.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm (ψ p)) ∈ collarDomain X.M := by
      change (J2.symm (ψ p)).2.1 0 < 1; rwa [hψr]
    dsimp only [OrientedSmoothManifold2.collarChartMap, g, comp_apply]
    rw [(c.preComp φ).extendVal_of_lt _ hpm1, c.extendVal_of_lt _ hpm2]
    apply congrArg (J2 ∘ eW); apply congrArg c.val; apply Subtype.ext; refine Prod.ext ?_ ?_
    · change φ (e₁.symm (J2.symm p).1) = e₂.symm (J2.symm (ψ p)).1
      rw [hpr1]; exact (e₂.left_inv hp1.2).symm
    · ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 = (J2.symm (ψ p)).2.1 0; rw [hpr2, hψr]
  have hψ : HasFDerivWithinAt ψ (prodMapDiag (deriv1 (e₂ ∘ φ ∘ e₁.symm) x.1) 1) (range J2) x := by
    simpa [ψ] using (hasFDerivAt_prod_diag hψ1 (hasFDerivAt_smul_fin1 1 x.2)).hasFDerivWithinAt (s := range J2)
  have hmaps : MapsTo ψ (range J2) (range J2) := by rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨(e₂ (φ (e₁.symm a)), b), rfl⟩
  have hcomp := (hg_diff.hasFDerivWithinAt.comp x hψ hmaps).congr_of_eventuallyEq hcongr (hcongr.self_of_nhdsWithin hrg)
  change 0 < ε * s * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap (c.preComp φ) e₁ eW w₀) (range J2) x)
  rw [hcomp.fderivWithin (J2.uniqueDiffOn x hrg), det2_comp, det2_prodMapDiag, mul_one]
  have hdφ := hφ e₁ he₁ e₂ he₂ x.1 (hxr1 ▸ hx1.1) (by simpa [x'M, hxr1] using hφm)
  rcases hε with rfl | rfl <;> nlinarith

end SymmetryPhysics.Topology.GeometricBordism
