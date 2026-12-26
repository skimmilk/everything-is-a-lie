/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismExtension

/-!
# Local Gluing Helpers and Bordism Body Embedding

Provides the local smoothness, immersion, boundary, and seam helpers together with
`exists_bodyMapData`: for any smooth collared bordism `B : SmoothBordism s t` and smooth
embeddings `e_s : s.M → ℝ^{n+k}`, `e_t : t.M → ℝ^{n+k}`, constructs a smooth injective immersion
`F_W : B.W → ℝ^{n+k+L} × ℝ` that is straight (`(pad e_s, t)` and `(pad e_t, 1 - t)`) on the
`[0, 1/4]` boundary collars of `B.W`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Local smoothness, immersion, gluing, and boundary helpers -/

section GluingHelpers

lemma hasMFDerivAt_icc_val (r : Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r ∧
    ∃ c : ℝ, c ≠ 0 ∧ HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  let J := 𝓡∂ 1
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) | v 0 < 1} := isOpen_lt p0.continuous continuous_const
  by_cases hr : (r : ℝ) < 1
  · have hch : chartAt (EuclideanHalfSpace 1) r = IccLeftChart (0 : ℝ) 1 := Icc_chartedSpaceChartAt_of_le_top hr
    have hpt : (extChartAt J r r) 0 = (r : ℝ) := by
      change ((J (chartAt (EuclideanHalfSpace 1) r r)) : EuclideanSpace ℝ (Fin 1)) 0 = (r : ℝ)
      rw [hch]; change (r : ℝ) - 0 = (r : ℝ); ring
    have hev : ∀ᶠ v in 𝓝[Set.range J] extChartAt J r r,
        ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ (extChartAt J r).symm) v = p0 v := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (extChartAt J r r) 0 < 1 by rw [hpt]; exact hr)),
        self_mem_nhdsWithin] with v hv1 hv0
      rcases hv0 with ⟨q, rfl⟩
      have hq1 : q.1 0 < 1 := hv1
      change (((chartAt (EuclideanHalfSpace 1) r).symm (J.symm (J q))) : ℝ) = q.1 0
      rw [hch, J.left_inv q]
      change min (q.1 0 + 0) 1 = q.1 0; rw [add_zero, min_eq_left hq1.le]
    have hval : ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ (extChartAt J r).symm) (extChartAt J r r) = p0 (extChartAt J r r) := by
      change (((extChartAt J r).symm (extChartAt J r r)) : ℝ) = (extChartAt J r r) 0
      rw [(extChartAt J r).left_inv (mem_extChartAt_source r), hpt]
    refine ⟨contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,
      p0.contDiff.contDiffWithinAt.congr_of_eventuallyEq hev hval⟩, 1, one_ne_zero, ?_⟩
    rw [one_smul]; exact ⟨continuous_subtype_val.continuousAt,
      p0.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev hval⟩
  · have hr1 : (r : ℝ) = 1 := le_antisymm r.2.2 (not_lt.mp hr)
    have hch : chartAt (EuclideanHalfSpace 1) r = IccRightChart (0 : ℝ) 1 :=
      Icc_chartedSpaceChartAt_of_top_le (le_of_eq hr1.symm)
    have hpt : (extChartAt J r r) 0 = 0 := by
      change ((J (chartAt (EuclideanHalfSpace 1) r r)) : EuclideanSpace ℝ (Fin 1)) 0 = 0
      rw [hch]; change 1 - (r : ℝ) = 0; linarith
    have hev : ∀ᶠ v in 𝓝[Set.range J] extChartAt J r r,
        ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ (extChartAt J r).symm) v = 1 + (-1 : ℝ) * p0 v := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (extChartAt J r r) 0 < 1 by rw [hpt]; norm_num)),
        self_mem_nhdsWithin] with v hv1 hv0
      rcases hv0 with ⟨q, rfl⟩
      have hq1 : q.1 0 < 1 := hv1
      change (((chartAt (EuclideanHalfSpace 1) r).symm (J.symm (J q))) : ℝ) = 1 + (-1 : ℝ) * q.1 0
      rw [hch, J.left_inv q]
      change max (1 - q.1 0) 0 = 1 + (-1 : ℝ) * q.1 0; rw [max_eq_left (by linarith)]; ring
    have hval : ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ (extChartAt J r).symm) (extChartAt J r r) =
        1 + (-1 : ℝ) * p0 (extChartAt J r r) := by
      change (((extChartAt J r).symm (extChartAt J r r)) : ℝ) = 1 + (-1 : ℝ) * (extChartAt J r r) 0
      rw [(extChartAt J r).left_inv (mem_extChartAt_source r), hpt, hr1]; ring
    have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => (1 : ℝ) + (-1 : ℝ) * p0 v)
        ((-1 : ℝ) • p0) (extChartAt J r r) :=
      (p0.hasFDerivAt.const_mul (-1 : ℝ)).const_add 1
    refine ⟨contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,
      (contDiff_const.add (contDiff_const.mul p0.contDiff)).contDiffWithinAt.congr_of_eventuallyEq hev hval⟩,
      -1, by norm_num, ⟨continuous_subtype_val.continuousAt, hlin.hasFDerivWithinAt.congr_of_eventuallyEq hev hval⟩⟩

lemma hasMFDerivAt_halfCoord (t : EuclideanHalfSpace 1) :
    ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun q : EuclideanHalfSpace 1 => q.1 0) t ∧
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun q : EuclideanHalfSpace 1 => q.1 0) t
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  let J := 𝓡∂ 1
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hev : ∀ᶠ v in 𝓝[Set.range J] extChartAt J t t,
      ((fun q : EuclideanHalfSpace 1 => q.1 0) ∘ (extChartAt J t).symm) v = p0 v := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    rcases hv with ⟨q, rfl⟩
    change ((chartAt (EuclideanHalfSpace 1) t).symm (J.symm (J q))).1 0 = q.1 0
    rw [J.left_inv q, chartAt_self_eq]; rfl
  have hval : ((fun q : EuclideanHalfSpace 1 => q.1 0) ∘ (extChartAt J t).symm) (extChartAt J t t) =
      p0 (extChartAt J t t) := by
    change ((extChartAt J t).symm (extChartAt J t t)).1 0 = (extChartAt J t t) 0
    rw [(extChartAt J t).left_inv (mem_extChartAt_source t), extChartAt_coe, chartAt_self_eq]; rfl
  exact ⟨contMDiffAt_iff.mpr ⟨continuous_halfCoord.continuousAt,
      p0.contDiff.contDiffWithinAt.congr_of_eventuallyEq hev hval⟩,
    ⟨continuous_halfCoord.continuousAt, p0.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev hval⟩⟩

lemma injective_mfderiv_of_proj_and_height {n k L : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {F : M × EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ}
    {x : M} {t : EuclideanHalfSpace 1} {h : ℝ → ℝ}
    (hF : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F (x, t))
    (hh : ContDiff ℝ ∞ h) (hd : deriv h (t.1 0) ≠ 0)
    (heq1 : (fun p => ((packEquiv (n + k) L).symm (F p).1).1) =ᶠ[𝓝 (x, t)] fun p => e p.1)
    (heq2 : (fun p => (F p).2) =ᶠ[𝓝 (x, t)] fun p => h (p.2.1 0)) :
    Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F (x, t)) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  let π₁ : (EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((packEquiv (n + k) L).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _))
  let π₂ : (EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  have h1 := ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (x, t)
    (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1) (x := (x, t)))
  have h2 := (((hh.differentiable (by simp) (t.1 0)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp t
    (hasMFDerivAt_halfCoord t).2).comp (x, t)
    (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡∂ 1) (x := (x, t))))
  have hc1 := (π₁.hasFDerivAt.hasMFDerivAt.comp (x, t) (hF.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hc2 := (π₂.hasFDerivAt.hasMFDerivAt.comp (x, t) (hF.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  change mfderiv J (𝓡 (n + k)) (fun p => ((packEquiv (n + k) L).symm (F p).1).1) (x, t) = _ at hc1
  change mfderiv J 𝓘(ℝ, ℝ) (fun p => (F p).2) (x, t) = _ at hc2
  rw [heq1.mfderiv_eq] at hc1; rw [heq2.mfderiv_eq] at hc2
  change mfderiv J (𝓡 (n + k)) (e ∘ Prod.fst) (x, t) = _ at hc1
  change mfderiv J 𝓘(ℝ, ℝ) ((h ∘ fun q : EuclideanHalfSpace 1 => q.1 0) ∘ Prod.snd) (x, t) = _ at hc2
  rw [h1.mfderiv] at hc1; rw [h2.mfderiv] at hc2
  intro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ hvw
  have hfst : mfderiv (𝓡 n) (𝓡 (n + k)) e x v₁ = mfderiv (𝓡 n) (𝓡 (n + k)) e x w₁ :=
    (DFunLike.congr_fun hc1 (v₁, v₂)).trans ((congrArg π₁ hvw).trans (DFunLike.congr_fun hc1 (w₁, w₂)).symm)
  have hsnd : deriv h (t.1 0) * v₂ 0 = deriv h (t.1 0) * w₂ 0 := by
    have hab := (DFunLike.congr_fun hc2 (v₁, v₂)).trans
      ((congrArg π₂ hvw).trans (DFunLike.congr_fun hc2 (w₁, w₂)).symm)
    change v₂ 0 * deriv h (t.1 0) = w₂ 0 * deriv h (t.1 0) at hab; linarith
  refine Prod.ext (he_imm x hfst) ?_; ext i; rw [Subsingleton.elim i 0]; exact mul_left_cancel₀ hd hsnd

lemma contMDiffAt_and_imm_on_open {E H W₁ W₂ F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace W₁] [ChartedSpace H W₁] [IsManifold J ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H W₂] [IsManifold J ∞ W₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens W₁} {V : TopologicalSpace.Opens W₂}
    (Φ : Diffeomorph J J U V ∞) {f₁ : W₁ → F} {f₂ : W₂ → F} (u : U)
    (hmatch : ∀ w : U, f₂ (Φ w).1 = f₁ w.1)
    (hf : ContMDiffAt J 𝓘(ℝ, F) ∞ f₁ u.1) (hinj : Injective (mfderiv J 𝓘(ℝ, F) f₁ u.1)) :
    ContMDiffAt J 𝓘(ℝ, F) ∞ f₂ (Φ u).1 ∧ Injective (mfderiv J 𝓘(ℝ, F) f₂ (Φ u).1) := by
  have hι_cd : ContMDiffAt J J ∞ (Subtype.val : U → W₁) u := contMDiff_subtype_val u
  have hsub_cd : ContMDiffAt J 𝓘(ℝ, F) ∞ (fun w : U => f₂ (Φ w).1) u := by
    rw [show (fun w : U => f₂ (Φ w).1) = f₁ ∘ Subtype.val from funext hmatch]
    exact (contMDiffAt_subtype_iff (U := U) (f := f₁) (x := u)).mpr hf
  have hsub_inj : Injective (mfderiv J 𝓘(ℝ, F) (fun w : U => f₂ (Φ w).1) u) := by
    rw [show (fun w : U => f₂ (Φ w).1) = f₁ ∘ Subtype.val from funext hmatch]
    rw [mfderiv_comp u (hf.mdifferentiableAt (by simp)) (hι_cd.mdifferentiableAt (by simp))]
    let inv : W₁ → U := fun w => if hw : w ∈ U then ⟨w, hw⟩ else u
    have hinv : ContMDiffAt J J ∞ inv u.1 :=
      (contMDiffAt_subtype_iff (U := U) (f := inv) (x := u)).mp
        (contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [inv, w.2]))
    have hi := mfderiv_comp u (hinv.mdifferentiableAt (by simp)) (hι_cd.mdifferentiableAt (by simp))
    rw [show (inv ∘ Subtype.val) = id from funext fun w => by simp [inv, w.2], mfderiv_id] at hi
    exact hinj.comp fun v₁ v₂ hv => by
      have := congrArg (mfderiv J J inv u.1) hv
      exact (DFunLike.congr_fun hi v₁).trans (this.trans (DFunLike.congr_fun hi v₂).symm)
  exact contMDiffAt_and_imm_of_openDiffeo Φ u hsub_cd hsub_inj

lemma contMDiffAt_and_imm_cyl {n k L : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (a b : ℝ) (hb : b ≠ 0) (p : M × Icc (0 : ℝ) 1) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞
      (fun q : M × Icc (0 : ℝ) 1 => (packEquiv (n + k) L (e q.1, 0), a + b * (q.2 : ℝ))) p ∧
    Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ)
      (fun q : M × Icc (0 : ℝ) 1 => (packEquiv (n + k) L (e q.1, 0), a + b * (q.2 : ℝ))) p) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  obtain ⟨hr_cd, c, hc, hr_d⟩ := hasMFDerivAt_icc_val p.2
  let f : M × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ :=
    fun q => (packEquiv (n + k) L (e q.1, 0), a + b * (q.2 : ℝ))
  have hf : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ f p :=
    ((packEquiv (n + k) L).contDiff.contMDiff.contMDiffAt.comp p
      (((he p.1).comp p contMDiff_fst.contMDiffAt).prodMk_space contMDiffAt_const)).prodMk_space
      (contMDiffAt_const.add (contMDiffAt_const.mul (hr_cd.comp p contMDiff_snd.contMDiffAt)))
  refine ⟨hf, ?_⟩
  let π₁ : (EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((packEquiv (n + k) L).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _))
  let π₂ : (EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  have hd1 := ((he p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1) (x := p))
  have haff : HasFDerivAt (fun t : ℝ => a + b * t) (b • ContinuousLinearMap.id ℝ ℝ) (p.2 : ℝ) :=
    ((hasFDerivAt_id (p.2 : ℝ)).const_mul b).const_add a
  have hd2 := (haff.hasMFDerivAt.comp p.2 hr_d).comp p (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡∂ 1) (x := p))
  have hc1 := (π₁.hasFDerivAt.hasMFDerivAt.comp p (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hc2 := (π₂.hasFDerivAt.hasMFDerivAt.comp p (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show (π₁ ∘ f) = e ∘ Prod.fst from funext fun q => by simp [π₁, f], hd1.mfderiv] at hc1
  rw [show (π₂ ∘ f) = ((fun t : ℝ => a + b * t) ∘ Subtype.val) ∘ Prod.snd from rfl, hd2.mfderiv] at hc2
  intro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ hvw
  have hfst : mfderiv (𝓡 n) (𝓡 (n + k)) e p.1 v₁ = mfderiv (𝓡 n) (𝓡 (n + k)) e p.1 w₁ :=
    (DFunLike.congr_fun hc1 (v₁, v₂)).trans ((congrArg π₁ hvw).trans (DFunLike.congr_fun hc1 (w₁, w₂)).symm)
  have hsnd : (b * c) * v₂ 0 = (b * c) * w₂ 0 := by
    have x := (DFunLike.congr_fun hc2 (v₁, v₂)).trans ((congrArg π₂ hvw).trans (DFunLike.congr_fun hc2 (w₁, w₂)).symm)
    change b * (c * v₂ 0) = b * (c * w₂ 0) at x; linarith
  refine Prod.ext (he_imm p.1 hfst) ?_; ext i; rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (mul_ne_zero hb hc) hsnd

lemma contMDiffAt_and_imm_liftMap {n k L : ℕ} {N W₁ W₂ : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₁]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₂]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₂]
    (D : GluingData (𝓡 n) ∞ N W₁ W₂)
    {F₁ : W₁ → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ} {F₂ : W₂ → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ}
    (hcompat : ∀ x, F₁ (D.c₁.bdy x) = F₂ (D.c₂.bdy x))
    (hF₁ : ∀ w₁, ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F₁ w₁ ∧
      Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F₁ w₁))
    (hF₂ : ∀ w₂, ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F₂ w₂ ∧
      Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F₂ w₂))
    {e : N → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) {a b c : ℝ} (ha : a < 1) (hb : 1 < b)
    (hseam : ∀ (x₀ : N) (p : N × EuclideanHalfSpace 1), a < p.2.1 0 → p.2.1 0 < b →
      D.liftMap F₁ F₂ hcompat ((D.seamHomeo x₀).symm p) = (packEquiv (n + k) L (e p.1, 0), p.2.1 0 + c))
    (z : D.GluedManifold) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ (D.liftMap F₁ F₂ hcompat) z ∧
    Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) (D.liftMap F₁ F₂ hcompat) z) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  rcases D.mem_U_seam_or_U₁_or_U₂ z with hzS | ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
  · let x₀ := (D.nonempty_N_of_mem_U_seam hzS).some; let p := D.seamHomeo x₀ z
    by_cases hband : a < p.2.1 0 ∧ p.2.1 0 < b
    · have hnhds : {q : N × EuclideanHalfSpace 1 | a < q.2.1 0 ∧ q.2.1 0 < b} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)).inter
          (isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const)).mem_nhds hband
      have hcd_loc := (((packEquiv (n + k) L).contDiff.contMDiff.contMDiffAt.comp p
          (((he p.1).comp p contMDiff_fst.contMDiffAt).prodMk_space contMDiffAt_const)).prodMk_space
          (((hasMFDerivAt_halfCoord p.2).1.comp p contMDiff_snd.contMDiffAt).add contMDiffAt_const)).congr_of_eventuallyEq
        (Filter.Eventually.mono hnhds fun q hq => hseam x₀ q hq.1 hq.2)
      exact contMDiffAt_and_imm_seam D x₀ hzS hcd_loc (injective_mfderiv_of_proj_and_height he he_imm hcd_loc
        (contDiff_id.add (contDiff_const (c := c))) (by simp)
        (Filter.Eventually.mono hnhds fun q hq => by simp [hseam x₀ q hq.1 hq.2])
        (Filter.Eventually.mono hnhds fun q hq => by simp [hseam x₀ q hq.1 hq.2]))
    · have hp1 : p.2.1 0 ≠ 1 := fun h1 => hband ⟨by linarith, by linarith⟩
      rcases hzS with ⟨w₁, _, rfl⟩ | ⟨w₂, _, rfl⟩
      · have hnb : w₁ ∉ Set.range D.c₁.bdy := by
          rintro ⟨x, rfl⟩; apply hp1; change ((D.seamToFun x₀ (D.ι₁ (D.c₁.bdy x))).2.1 0) = 1
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁]; rw [dif_pos (D.c₁.bdy_mem_target x)]; simp [D.c₁.symmVal_bdy]
        exact contMDiffAt_and_imm_on_open D.openEmbedLeftDiffeo ⟨w₁, hnb⟩ (fun _ => rfl) (hF₁ w₁).1 (hF₁ w₁).2
      · have hnb : w₂ ∉ Set.range D.c₂.bdy := by
          rintro ⟨x, rfl⟩; apply hp1; change ((D.seamToFun x₀ (D.ι₂ (D.c₂.bdy x))).2.1 0) = 1
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂]; rw [dif_pos (D.c₂.bdy_mem_target x)]; simp [D.c₂.symmVal_bdy]
        exact contMDiffAt_and_imm_on_open D.openEmbedRightDiffeo ⟨w₂, hnb⟩ (fun _ => rfl) (hF₂ w₂).1 (hF₂ w₂).2
  · exact contMDiffAt_and_imm_on_open D.openEmbedLeftDiffeo ⟨w₁, hw₁⟩ (fun _ => rfl) (hF₁ w₁).1 (hF₁ w₁).2
  · exact contMDiffAt_and_imm_on_open D.openEmbedRightDiffeo ⟨w₂, hw₂⟩ (fun _ => rfl) (hF₂ w₂).1 (hF₂ w₂).2

lemma icc_eq_zero_or_one_of_mem_boundary {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {p : M × Icc (0 : ℝ) 1} (hp : p ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary (M × Icc (0 : ℝ) 1)) :
    (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  by_contra h; push Not at h
  have hpos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm h.1)
  have hlt1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 h.2
  let J := (𝓡 n).prod (𝓡∂ 1); let eM := chartAt (EuclideanSpace ℝ (Fin n)) p.1
  let e := eM.prod (IccLeftChart (0 : ℝ) 1)
  have he : e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (M × Icc (0 : ℝ) 1) := by
    have hc := chart_mem_atlas (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)
    rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num)] at hc
    exact Set.mem_image2.mpr ⟨eM, chart_mem_atlas _ p.1, _, hc, rfl⟩
  have hpe : p ∈ e.source := ⟨mem_chart_source _ p.1, hlt1⟩
  exact (J.isBoundaryPoint_iff_not_isInteriorPoint p).mp hp <| by
    rw [J.isInteriorPoint_iff_of_mem_atlas enatTop_ne_zero he hpe]
    refine e.mem_interior_extend_target (e.map_source hpe) ?_
    rw [InteriorManifold.mem_interior_range_prod_iff]; change 0 < (p.2 : ℝ) - 0; linarith

lemma contMDiffAt_seamHomeo_symm {n : ℕ} {N W₁ W₂ : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₁]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₂]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₂]
    (D : GluingData (𝓡 n) ∞ N W₁ W₂) (x₀ : N) {p : N × EuclideanHalfSpace 1} (hp : p ∈ seamDomain N) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (D.seamHomeo x₀).symm p := by
  let J := (𝓡 n).prod (𝓡∂ 1); let eN := chartAt (EuclideanSpace ℝ (Fin n)) p.1; let φ := D.seamChart x₀ eN
  let ψ : OpenPartialHomeomorph (N × EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  have hφ : φ ∈ atlas _ D.GluedManifold := Or.inr ⟨x₀, eN, chart_mem_atlas _ p.1, rfl⟩
  have hψ : ψ ∈ atlas _ (N × EuclideanHalfSpace 1) :=
    Set.mem_image2.mpr ⟨eN, chart_mem_atlas _ p.1, _, mem_singleton _, rfl⟩
  have hpt : (D.seamHomeo x₀).symm p ∈ φ.source := ⟨(D.seamHomeo x₀).map_target hp, by
    change (D.seamHomeo x₀) ((D.seamHomeo x₀).symm p) ∈ ψ.source
    rw [(D.seamHomeo x₀).right_inv hp]; exact ⟨mem_chart_source _ p.1, mem_univ _⟩⟩
  have hψp : ψ p = φ ((D.seamHomeo x₀).symm p) := by
    change ψ p = ψ ((D.seamHomeo x₀) ((D.seamHomeo x₀).symm p)); rw [(D.seamHomeo x₀).right_inv hp]
  refine (((contMDiffOn_symm_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hφ)).contMDiffAt
    (φ.open_target.mem_nhds (hψp ▸ φ.map_source hpt))).comp p
    ((contMDiffOn_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hψ)).contMDiffAt
      (ψ.open_source.mem_nhds ⟨mem_chart_source _ p.1, mem_univ _⟩))).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem ((D.seamHomeo x₀).open_target.mem_nhds hp)
    (ψ.open_source.mem_nhds ⟨mem_chart_source _ p.1, mem_univ _⟩)] with q hq
  change (D.seamHomeo x₀).symm q = (D.seamHomeo x₀).symm (ψ.symm (ψ q)); rw [ψ.left_inv hq.2]

lemma contMDiffAt_mkHalfClamped_of_pos {c : ℝ} (hc : 0 < c) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ mkHalfClamped c := by
  have hcont : ContinuousAt mkHalfClamped c :=
    (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id.max continuous_const)) _).continuousAt
  rw [contMDiffAt_iff]; refine ⟨hcont, ?_⟩
  have hev : ∀ᶠ x in 𝓝 c,
      extChartAt (𝓡∂ 1) (mkHalfClamped c) (mkHalfClamped x) = WithLp.toLp 2 (fun _ : Fin 1 => x) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hc] with x hx
    ext i; rw [Subsingleton.elim i 0]
    rw [extChartAt_coe, chartAt_self_eq]
    change max x 0 = x; exact max_eq_left (le_of_lt hx)
  exact ((PiLp.contDiff_toLp.contDiffAt.comp c (contDiff_pi.mpr fun _ => contDiff_id).contDiffAt).congr_of_eventuallyEq
    hev).contDiffWithinAt

end GluingHelpers

/-! ### 2. Collared bordism body map `F_W` on `B.W` -/

section BodyMap

/-- Smooth injective immersion of a collared bordism body `B.W` into `ℝ^{n+k+L} × ℝ` that is
straight on the `[0, 1/4]` boundary collars. -/
structure BodyMapData {n k : ℕ} {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)}
    (B : SmoothBordism s t)
    (e_s : s.M → EuclideanSpace ℝ (Fin (n + k)))
    (e_t : t.M → EuclideanSpace ℝ (Fin (n + k))) where
  L : ℕ
  F_W : B.W → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ
  cd_imm : ∀ w : B.W,
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F_W w ∧
    Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F_W w)
  inj : Injective F_W
  bounds : ∀ w : B.W, 0 ≤ (F_W w).2 ∧ (F_W w).2 ≤ 1
  on_left : ∀ (x : s.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1), r.1 0 ≤ 1 / 4 →
    F_W (B.leftCollar.val ⟨(x, r), hr⟩) = (packEquiv (n + k) L (e_s x, 0), r.1 0)
  on_right : ∀ (y : t.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1), r.1 0 ≤ 1 / 4 →
    F_W (B.rightCollar.val ⟨(y, r), hr⟩) = (packEquiv (n + k) L (e_t y, 0), 1 - r.1 0)
  left_capture : ∀ w : B.W, (F_W w).2 < 1 / 4 →
    ∃ x : s.M, F_W w = (packEquiv (n + k) L (e_s x, 0), (F_W w).2)
  right_capture : ∀ w : B.W, 3 / 4 < (F_W w).2 →
    ∃ y : t.M, F_W w = (packEquiv (n + k) L (e_t y, 0), (F_W w).2)

/-- Constructs `BodyMapData B e_s e_t` by blending a Euclidean embedding of `B.W` with the
boundary embeddings `e_s`, `e_t` along the collars. -/
theorem exists_bodyMapData {n k : ℕ} {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)}
    (B : SmoothBordism s t)
    {e_s : s.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_s : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_s) (he_s_inj : Injective e_s)
    (he_s_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_s x))
    {e_t : t.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_t : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_t) (he_t_inj : Injective e_t)
    (he_t_imm : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_t y)) :
    Nonempty (BodyMapData B e_s e_t) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  obtain ⟨L, g, hg_cd, hg_emb, hg_imm⟩ := exists_embedding_euclidean_of_compact (I := J) (M := B.W)
  let PE := packEquiv (n + k) L
  let z₀_W : B.W → EuclideanSpace ℝ (Fin (n + k)) := fun w =>
    if hwL : w ∈ B.leftCollar.target then rho ((B.leftCollar.symmVal ⟨w, hwL⟩).2.1 0) • e_s (B.leftCollar.symmVal ⟨w, hwL⟩).1
    else if hwR : w ∈ B.rightCollar.target then rho ((B.rightCollar.symmVal ⟨w, hwR⟩).2.1 0) • e_t (B.rightCollar.symmVal ⟨w, hwR⟩).1
    else 0
  let u_W : B.W → EuclideanSpace ℝ (Fin L) := fun w =>
    if hwL : w ∈ B.leftCollar.target then sigma ((B.leftCollar.symmVal ⟨w, hwL⟩).2.1 0) • g w
    else if hwR : w ∈ B.rightCollar.target then sigma ((B.rightCollar.symmVal ⟨w, hwR⟩).2.1 0) • g w
    else g w
  let τ_W : B.W → ℝ := fun w =>
    if hwL : w ∈ B.leftCollar.target then psiL ((B.leftCollar.symmVal ⟨w, hwL⟩).2.1 0)
    else if hwR : w ∈ B.rightCollar.target then 1 - psiL ((B.rightCollar.symmVal ⟨w, hwR⟩).2.1 0)
    else 1 / 2
  let F_W : B.W → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ := fun w => (PE (z₀_W w, u_W w), τ_W w)
  have hFW_L : ∀ (x : s.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      let w := B.leftCollar.val ⟨(x, r), hr⟩
      z₀_W w = rho (r.1 0) • e_s x ∧ u_W w = sigma (r.1 0) • g w ∧ τ_W w = psiL (r.1 0) := fun x r hr => by
    have hw := B.leftCollar.val_mem_target ⟨(x, r), hr⟩
    exact ⟨by dsimp only [z₀_W]; rw [dif_pos hw, B.leftCollar.symmVal_val],
      by dsimp only [u_W]; rw [dif_pos hw, B.leftCollar.symmVal_val],
      by dsimp only [τ_W]; rw [dif_pos hw, B.leftCollar.symmVal_val]⟩
  have hFW_R : ∀ (y : t.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      let w := B.rightCollar.val ⟨(y, r), hr⟩
      z₀_W w = rho (r.1 0) • e_t y ∧ u_W w = sigma (r.1 0) • g w ∧ τ_W w = 1 - psiL (r.1 0) := fun y r hr => by
    have hw := B.rightCollar.val_mem_target ⟨(y, r), hr⟩
    have hnotL := Set.disjoint_right.mp B.disjoint_collars hw
    exact ⟨by dsimp only [z₀_W]; rw [dif_neg hnotL, dif_pos hw, B.rightCollar.symmVal_val],
      by dsimp only [u_W]; rw [dif_neg hnotL, dif_pos hw, B.rightCollar.symmVal_val],
      by dsimp only [τ_W]; rw [dif_neg hnotL, dif_pos hw, B.rightCollar.symmVal_val]⟩
  have hpsi_le : ∀ r : ℝ, psiL r ≤ 1 / 2 := fun r =>
    if h : r < 1 / 2 then (psiL_lt_half h).le else by rw [psiL_of_ge (not_lt.mp h)]
  have hbounds : ∀ w : B.W, 0 ≤ τ_W w ∧ τ_W w ≤ 1 := fun w => by
    dsimp only [τ_W]; split_ifs with hL hR
    · exact ⟨psiL_nonneg (B.leftCollar.symmVal ⟨w, hL⟩).2.2, by linarith [hpsi_le ((B.leftCollar.symmVal ⟨w, hL⟩).2.1 0)]⟩
    · exact ⟨by linarith [hpsi_le ((B.rightCollar.symmVal ⟨w, hR⟩).2.1 0)],
        by linarith [psiL_nonneg (B.rightCollar.symmVal ⟨w, hR⟩).2.2]⟩
    · norm_num
  have hcd_collar : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] (c : BoundaryCollar (𝓡 n) ∞ M B.W)
      (eM : M → EuclideanSpace ℝ (Fin (n + k))) (heM : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ eM)
      (hτc : ℝ → ℝ) (hhτc : ContDiff ℝ ∞ hτc)
      (hmatch : ∀ (x : M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
        F_W (c.val ⟨(x, r), hr⟩) = (PE (rho (r.1 0) • eM x, sigma (r.1 0) • g (c.val ⟨(x, r), hr⟩)), hτc (r.1 0)))
      {w : B.W} (hw : w ∈ c.target),
      ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F_W w := by
    intro M _ _ _ c eM heM hτc hhτc hmatch w hw
    let q : collarOpen M := c.toDiffeomorph.symm ⟨w, hw⟩
    have hg_loc : ContMDiffAt J (𝓡 L) ∞
        (fun p : M × EuclideanHalfSpace 1 => g (c.toDiffeomorph (if hp : p ∈ collarDomain M then ⟨p, hp⟩ else q)).1) q.1 :=
      (contMDiffAt_subtype_iff (U := collarOpen M) (x := q)).mp
        (((hg_cd _).comp q (contMDiff_subtype_val.contMDiffAt.comp q c.toDiffeomorph.contMDiffAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => by dsimp only [Function.comp_apply]; rw [dif_pos (show p.1 ∈ collarDomain M from p.2)]))
    have ht_cd : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun p : M × EuclideanHalfSpace 1 => p.2.1 0) q.1 :=
      (hasMFDerivAt_halfCoord q.1.2).1.comp q.1 (contMDiff_snd (I := 𝓡 n) (J := 𝓡∂ 1)).contMDiffAt
    have hsub : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞
        (fun p : M × EuclideanHalfSpace 1 =>
          (PE (rho (p.2.1 0) • eM p.1,
               sigma (p.2.1 0) • g (c.toDiffeomorph (if hp : p ∈ collarDomain M then ⟨p, hp⟩ else q)).1),
           hτc (p.2.1 0))) q.1 :=
      (PE.contDiff.contMDiff.contMDiffAt.comp q.1
        (((contDiff_rho.contMDiff.contMDiffAt.comp q.1 ht_cd).smul
          ((heM q.1.1).comp q.1 contMDiff_fst.contMDiffAt)).prodMk_space
          ((contDiff_sigma.contMDiff.contMDiffAt.comp q.1 ht_cd).smul hg_loc))).prodMk_space
        (hhτc.contMDiff.contMDiffAt.comp q.1 ht_cd)
    have hcomp : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ (fun p : collarOpen M => F_W (c.val p)) q :=
      ((contMDiffAt_subtype_iff (U := collarOpen M) (x := q)).mpr hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ⟨⟨x, r⟩, hr⟩ => by
          dsimp only [Function.comp_apply]; rw [dif_pos (show (x, r) ∈ collarDomain M from hr)]; exact hmatch x r hr)
    have hV : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞
        (F_W ∘ (Subtype.val : c.targetOpen → B.W)) ⟨w, hw⟩ :=
      (hcomp.comp ⟨w, hw⟩ c.toDiffeomorph.symm.contMDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => by simp [BoundaryCollar.val, c.toDiffeomorph.apply_symm_apply])
    exact (contMDiffAt_subtype_iff (U := c.targetOpen) (f := F_W) (x := ⟨w, hw⟩)).mp hV
  have hFW_cd : ∀ w : B.W, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F_W w := by
    intro w
    by_cases hwL : w ∈ B.leftCollar.target
    · exact hcd_collar B.leftCollar e_s he_s psiL contDiff_psiL
        (fun x r hr => by have h := hFW_L x r hr; simp [F_W, h.1, h.2.1, h.2.2]) hwL
    · by_cases hwR : w ∈ B.rightCollar.target
      · exact hcd_collar B.rightCollar e_t he_t (fun r => 1 - psiL r) (contDiff_const.sub contDiff_psiL)
          (fun y r hr => by have h := hFW_R y r hr; simp [F_W, h.1, h.2.1, h.2.2]) hwR
      · have hO := (isClosed_collar_sublevel B.leftCollar (by norm_num : (3 / 4 : ℝ) < 1)).isOpen_compl.inter
          (isClosed_collar_sublevel B.rightCollar (by norm_num : (3 / 4 : ℝ) < 1)).isOpen_compl
        have hconst : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞
            (fun v : B.W => (PE (0, g v), (1 / 2 : ℝ))) w :=
          (PE.contDiff.contMDiff.contMDiffAt.comp w (contMDiffAt_const.prodMk_space (hg_cd w))).prodMk_space contMDiffAt_const
        refine hconst.congr_of_eventuallyEq (Filter.Eventually.mono
          (hO.mem_nhds ⟨fun ⟨h, _⟩ => hwL h, fun ⟨h, _⟩ => hwR h⟩) fun v ⟨hvL, hvR⟩ => ?_)
        have hLgt : ∀ h : v ∈ B.leftCollar.target, 3 / 4 < (B.leftCollar.symmVal ⟨v, h⟩).2.1 0 :=
          fun h => not_le.mp fun hle => hvL ⟨h, hle⟩
        have hRgt : ∀ h : v ∈ B.rightCollar.target, 3 / 4 < (B.rightCollar.symmVal ⟨v, h⟩).2.1 0 :=
          fun h => not_le.mp fun hle => hvR ⟨h, hle⟩
        dsimp only [F_W, z₀_W, u_W, τ_W]; split_ifs with h1 h2
        · rw [rho_of_ge (hLgt h1).le, zero_smul, sigma_of_ge (by linarith [hLgt h1]), one_smul,
            psiL_of_ge (by linarith [hLgt h1])]
        · rw [rho_of_ge (hRgt h2).le, zero_smul, sigma_of_ge (by linarith [hRgt h2]), one_smul,
            psiL_of_ge (by linarith [hRgt h2])]; exact Prod.ext rfl (by norm_num)
        · rfl
  have himm_collar : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] (c : BoundaryCollar (𝓡 n) ∞ M B.W)
      (eM : M → EuclideanSpace ℝ (Fin (n + k))) (heM : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ eM)
      (heM_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) eM x))
      (hτc : ℝ → ℝ) (hhτc : ContDiff ℝ ∞ hτc)
      (hmatch : ∀ (x : M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
        F_W (c.val ⟨(x, r), hr⟩) = (PE (rho (r.1 0) • eM x, sigma (r.1 0) • g (c.val ⟨(x, r), hr⟩)), hτc (r.1 0)))
      {w : B.W} (hw : w ∈ c.target) (hlt : (c.symmVal ⟨w, hw⟩).2.1 0 < 1 / 2)
      (hd : deriv hτc ((c.symmVal ⟨w, hw⟩).2.1 0) ≠ 0),
      Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F_W w) := by
    intro M _ _ _ c eM heM heM_imm hτc hhτc hmatch w hw hlt hd
    let q : collarOpen M := c.toDiffeomorph.symm ⟨w, hw⟩
    have hq : (c.toDiffeomorph q).1 = w := c.val_symmVal ⟨w, hw⟩
    let F_loc : M × EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ :=
      fun p => if hp : p ∈ collarDomain M then F_W (c.val ⟨p, hp⟩) else F_W w
    have hFloc_cd : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F_loc q.1 :=
      (contMDiffAt_subtype_iff (U := collarOpen M) (f := F_loc) (x := q)).mp
        (((hFW_cd _).comp q (contMDiff_subtype_val.contMDiffAt.comp q c.toDiffeomorph.contMDiffAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => by
            dsimp only [Function.comp_apply, F_loc]; rw [dif_pos (show p.1 ∈ collarDomain M from p.2)]; rfl))
    have hnhds : {p : M × EuclideanHalfSpace 1 | p.2.1 0 < 1 / 2} ∈ 𝓝 q.1 :=
      (isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const).mem_nhds hlt
    have hFloc_inj := injective_mfderiv_of_proj_and_height heM heM_imm hFloc_cd hhτc hd
      (Filter.Eventually.mono hnhds fun ⟨x, r⟩ hr => by
        have hr1 : r.1 0 < 1 := by linarith
        simp [F_loc, collarDomain, hr1, hmatch x r hr1, PE, rho_of_le hr.le])
      (Filter.Eventually.mono hnhds fun ⟨x, r⟩ hr => by
        have hr1 : r.1 0 < 1 := by linarith
        simp [F_loc, collarDomain, hr1, hmatch x r hr1])
    have hres := (contMDiffAt_and_imm_on_open (f₂ := F_W) c.toDiffeomorph q
      (fun p => by dsimp only [F_loc]; rw [dif_pos (show p.1 ∈ collarDomain M from p.2)]; rfl) hFloc_cd hFloc_inj).2
    exact hq ▸ hres
  have hFW_imm : ∀ w : B.W, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F_W w) := by
    intro w
    by_cases hLhalf : ∃ hw : w ∈ B.leftCollar.target, (B.leftCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 2
    · rcases hLhalf with ⟨hw, hlt⟩
      exact himm_collar B.leftCollar e_s he_s he_s_imm psiL contDiff_psiL
        (fun x r hr => by have h := hFW_L x r hr; simp [F_W, h.1, h.2.1, h.2.2]) hw hlt (deriv_psiL_pos hlt).ne'
    · by_cases hRhalf : ∃ hw : w ∈ B.rightCollar.target, (B.rightCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 2
      · rcases hRhalf with ⟨hw, hlt⟩
        have hd : deriv (fun r : ℝ => 1 - psiL r) ((B.rightCollar.symmVal ⟨w, hw⟩).2.1 0) ≠ 0 := by
          rw [((contDiff_psiL.differentiable (by simp) _).hasDerivAt.const_sub 1).deriv]; linarith [deriv_psiL_pos hlt]
        exact himm_collar B.rightCollar e_t he_t he_t_imm (fun r => 1 - psiL r) (contDiff_const.sub contDiff_psiL)
          (fun y r hr => by have h := hFW_R y r hr; simp [F_W, h.1, h.2.1, h.2.2]) hw hlt hd
      · have hO := (isClosed_collar_sublevel B.leftCollar (by norm_num : (3 / 8 : ℝ) < 1)).isOpen_compl.inter
          (isClosed_collar_sublevel B.rightCollar (by norm_num : (3 / 8 : ℝ) < 1)).isOpen_compl
        let πu : (EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin L) :=
          (ContinuousLinearMap.snd ℝ _ _).comp (PE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))
        have heq_g : (πu ∘ F_W) =ᶠ[𝓝 w] g := by
          filter_upwards [hO.mem_nhds ⟨fun ⟨hw, hle⟩ => hLhalf ⟨hw, by linarith⟩,
            fun ⟨hw, hle⟩ => hRhalf ⟨hw, by linarith⟩⟩] with v ⟨hvL, hvR⟩
          change (PE.symm (PE (z₀_W v, u_W v))).2 = g v; rw [PE.symm_apply_apply]
          dsimp only [u_W]; split_ifs with h1 h2
          · rw [sigma_of_ge (not_le.mp fun hle => hvL ⟨h1, hle⟩).le, one_smul]
          · rw [sigma_of_ge (not_le.mp fun hle => hvR ⟨h2, hle⟩).le, one_smul]
          · rfl
        have hcomp := (πu.hasFDerivAt.hasMFDerivAt.comp w ((hFW_cd w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [heq_g.mfderiv_eq] at hcomp
        intro v₁ v₂ hv; apply hg_imm w
        exact (DFunLike.congr_fun hcomp v₁).trans ((congrArg πu hv).trans (DFunLike.congr_fun hcomp v₂).symm)
  have hL_of_lt : ∀ w, τ_W w < 1 / 2 → ∃ hw : w ∈ B.leftCollar.target, (B.leftCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 2 := by
    intro w hlt; by_contra h; dsimp only [τ_W] at hlt; split_ifs at hlt with h1 h2
    · rw [psiL_of_ge (not_lt.mp fun ht => h ⟨h1, ht⟩)] at hlt; linarith
    · linarith [hpsi_le ((B.rightCollar.symmVal ⟨w, h2⟩).2.1 0)]
    · linarith
  have hR_of_gt : ∀ w, 1 / 2 < τ_W w → ∃ hw : w ∈ B.rightCollar.target, (B.rightCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 2 := by
    intro w hgt; by_contra h; dsimp only [τ_W] at hgt; split_ifs at hgt with h1 h2
    · linarith [hpsi_le ((B.leftCollar.symmVal ⟨w, h1⟩).2.1 0)]
    · rw [psiL_of_ge (not_lt.mp fun ht => h ⟨h2, ht⟩)] at hgt; linarith
    · linarith
  have hFW_inj : Injective F_W := by
    intro w₁ w₂ hEq
    have hz : z₀_W w₁ = z₀_W w₂ := by simpa [F_W] using congrArg (fun p => (PE.symm p.1).1) hEq
    have hu : u_W w₁ = u_W w₂ := by simpa [F_W] using congrArg (fun p => (PE.symm p.1).2) hEq
    have hτ : τ_W w₁ = τ_W w₂ := congrArg Prod.snd hEq
    rcases lt_trichotomy (τ_W w₁) (1 / 2) with hlt | heq | hgt
    · obtain ⟨hw₁, ht₁⟩ := hL_of_lt w₁ hlt; obtain ⟨hw₂, ht₂⟩ := hL_of_lt w₂ (hτ ▸ hlt)
      simp only [z₀_W, hw₁, hw₂, ↓reduceDIte, rho_of_le ht₁.le, rho_of_le ht₂.le, one_smul] at hz
      simp only [τ_W, hw₁, hw₂, ↓reduceDIte] at hτ
      have hsv : B.leftCollar.symmVal ⟨w₁, hw₁⟩ = B.leftCollar.symmVal ⟨w₂, hw₂⟩ :=
        Prod.ext (he_s_inj hz) (by ext i; rw [Subsingleton.elim i 0]; exact strictMonoOn_psiL.injOn ht₁ ht₂ hτ)
      exact congrArg Subtype.val (B.leftCollar.toDiffeomorph.symm.injective (Subtype.ext hsv))
    · have hu_eq : ∀ w, τ_W w = 1 / 2 → u_W w = g w := fun w h0 => by
        dsimp only [u_W]; split_ifs with h1 h2
        · have hge : 1 / 2 ≤ (B.leftCollar.symmVal ⟨w, h1⟩).2.1 0 := not_lt.mp fun ht => by
            have : τ_W w < 1 / 2 := by simp only [τ_W, h1, ↓reduceDIte]; exact psiL_lt_half ht
            linarith
          rw [sigma_of_ge (by linarith), one_smul]
        · have hge : 1 / 2 ≤ (B.rightCollar.symmVal ⟨w, h2⟩).2.1 0 := not_lt.mp fun ht => by
            have : 1 / 2 < τ_W w := by
              simp only [τ_W, Set.disjoint_right.mp B.disjoint_collars h2, h2, ↓reduceDIte]; linarith [psiL_lt_half ht]
            linarith
          rw [sigma_of_ge (by linarith), one_smul]
        · rfl
      rw [hu_eq w₁ heq, hu_eq w₂ (hτ.symm.trans heq)] at hu; exact hg_emb.injective hu
    · obtain ⟨hw₁, ht₁⟩ := hR_of_gt w₁ hgt; obtain ⟨hw₂, ht₂⟩ := hR_of_gt w₂ (hτ ▸ hgt)
      have hnotL₁ := Set.disjoint_right.mp B.disjoint_collars hw₁
      have hnotL₂ := Set.disjoint_right.mp B.disjoint_collars hw₂
      simp only [z₀_W, hnotL₁, hnotL₂, hw₁, hw₂, ↓reduceDIte, rho_of_le ht₁.le, rho_of_le ht₂.le, one_smul] at hz
      simp only [τ_W, hnotL₁, hnotL₂, hw₁, hw₂, ↓reduceDIte] at hτ
      have hsv : B.rightCollar.symmVal ⟨w₁, hw₁⟩ = B.rightCollar.symmVal ⟨w₂, hw₂⟩ :=
        Prod.ext (he_t_inj hz) (by ext i; rw [Subsingleton.elim i 0]; exact strictMonoOn_psiL.injOn ht₁ ht₂ (by linarith))
      exact congrArg Subtype.val (B.rightCollar.toDiffeomorph.symm.injective (Subtype.ext hsv))
  refine ⟨{
    L := L, F_W := F_W, cd_imm := fun w => ⟨hFW_cd w, hFW_imm w⟩, inj := hFW_inj, bounds := hbounds,
    on_left := fun x r hr hr4 => by
      have h := hFW_L x r hr
      simp [F_W, PE, h.1, h.2.1, h.2.2, rho_of_le (by linarith : r.1 0 ≤ 1 / 2), sigma_of_le hr4, psiL_of_le hr4],
    on_right := fun y r hr hr4 => by
      have h := hFW_R y r hr
      simp [F_W, PE, h.1, h.2.1, h.2.2, rho_of_le (by linarith : r.1 0 ≤ 1 / 2), sigma_of_le hr4, psiL_of_le hr4],
    left_capture := fun w hlt => by
      obtain ⟨hw, ht⟩ := hL_of_lt w (by linarith)
      have hlt4 : (B.leftCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 4 := by
        by_contra hge; push Not at hge
        have hmono := strictMonoOn_psiL.monotoneOn (by norm_num : (1 / 4 : ℝ) ∈ Set.Iio (1 / 2)) ht hge
        rw [psiL_of_le le_rfl] at hmono
        have hτ : τ_W w = psiL ((B.leftCollar.symmVal ⟨w, hw⟩).2.1 0) := by dsimp only [τ_W]; rw [dif_pos hw]
        linarith
      refine ⟨(B.leftCollar.symmVal ⟨w, hw⟩).1, Prod.ext (congrArg PE (Prod.ext ?_ ?_)) rfl⟩
      · dsimp only [z₀_W]; rw [dif_pos hw, rho_of_le (by linarith : (B.leftCollar.symmVal ⟨w, hw⟩).2.1 0 ≤ 1 / 2), one_smul]
      · dsimp only [u_W]; rw [dif_pos hw, sigma_of_le hlt4.le, zero_smul],
    right_capture := fun w hgt => by
      obtain ⟨hw, ht⟩ := hR_of_gt w (by linarith)
      have hnotL := Set.disjoint_right.mp B.disjoint_collars hw
      have hlt4 : (B.rightCollar.symmVal ⟨w, hw⟩).2.1 0 < 1 / 4 := by
        by_contra hge; push Not at hge
        have hmono := strictMonoOn_psiL.monotoneOn (by norm_num : (1 / 4 : ℝ) ∈ Set.Iio (1 / 2)) ht hge
        rw [psiL_of_le le_rfl] at hmono
        have hτ : τ_W w = 1 - psiL ((B.rightCollar.symmVal ⟨w, hw⟩).2.1 0) := by
          dsimp only [τ_W]; rw [dif_neg hnotL, dif_pos hw]
        linarith
      refine ⟨(B.rightCollar.symmVal ⟨w, hw⟩).1, Prod.ext (congrArg PE (Prod.ext ?_ ?_)) rfl⟩
      · dsimp only [z₀_W]; rw [dif_neg hnotL, dif_pos hw, rho_of_le (by linarith : (B.rightCollar.symmVal ⟨w, hw⟩).2.1 0 ≤ 1 / 2), one_smul]
      · dsimp only [u_W]; rw [dif_neg hnotL, dif_pos hw, sigma_of_le hlt4.le, zero_smul] }⟩

end BodyMap

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
