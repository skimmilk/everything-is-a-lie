/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismLevelSetPush

/-!
# Two-Sided Collar Theorem for Regular Interior Level Sets

Assembles a smooth `TwoSidedCollarData d S M` around any compact regular interior level set
`S = {x ∈ int(M) | G x = c}` of a `C^∞` function `G : M → ℝ` on a compact Hausdorff smooth
`(d + 1)`-manifold with boundary `M`:

1. `exists_localLevelInverse`: block-triangular derivative + smooth inverse function theorem
   showing `Ψ(p, t) = levelPush d L t p.1` is a local diffeomorphism at every `(p, 0) ∈ S × {0}`.
2. `exists_uniform_level_width`: compactness tube lemma producing a uniform `ε ∈ (0, 1)` on which
   `Ψ` is globally injective and locally invertible on `S × (-ε, ε)`.
3. `exists_twoSidedCollar_of_regularLevel`: packages `TwoSidedCollarData d S M` with
   `P_lo = {x | G x ≤ c}`, `P_hi = {x | c ≤ G x}`, and `U ⊆ M \ ∂M`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section RegularLevelCollar

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]

/-! ### 1. Local Diffeomorphism of `levelPush` Along a Regular Level Set -/

private lemma exists_smooth_localDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {a : E} (ha : a ∈ U)
    (hinj : Injective (fderiv ℝ F a)) :
    ∃ φ : OpenPartialHomeomorph E E,
      a ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ z ∈ φ.source, φ z = F z) ∧
      ContDiffOn ℝ ∞ φ.symm φ.target := by
  have hFAt := hF.contDiffAt (hU.mem_nhds ha)
  have hbij : Bijective (fderiv ℝ F a) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap hbij).toContinuousLinearEquiv
  have hA : HasFDerivAt F (A : E →L[ℝ] E) a := (hFAt.differentiableAt (by simp)).hasFDerivAt
  let φ₀ := hFAt.toOpenPartialHomeomorph F hA (by simp)
  have hdet_cont : ContinuousOn (fun z ↦ (fderiv ℝ F z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn
  let V : Set E := φ₀.source ∩ (U ∩ {z | (fderiv ℝ F z).det ≠ 0})
  have hV_open : IsOpen V := φ₀.open_source.inter (hdet_cont.isOpen_inter_preimage hU isOpen_ne)
  have ha_det : (fderiv ℝ F a).det ≠ 0 := by
    let e := LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap hbij
    exact ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F a).toLinearMap).mp
      ⟨⟨(fderiv ℝ F a).toLinearMap, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
        LinearMap.ext e.symm_apply_apply⟩, rfl⟩).ne_zero
  have haφ₀ := hFAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  let φ := φ₀.restrOpen V hV_open
  refine ⟨φ, ⟨haφ₀, haφ₀, ha, ha_det⟩, fun _ hz ↦ hz.2.2.1, fun _ _ ↦ rfl, fun w hw ↦ ?_⟩
  have hzV : φ₀.symm w ∈ V := hw.2
  have hbijz : Bijective (fderiv ℝ F (φ₀.symm w)) := by
    obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F (φ₀.symm w)).toLinearMap).mpr
      (isUnit_iff_ne_zero.mpr hzV.2.2)
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, by
      have hR : (fderiv ℝ F (φ₀.symm w)).toLinearMap.comp u.inv = LinearMap.id := by rw [← hu]; exact u.val_inv
      simpa using LinearMap.congr_fun hR y⟩⟩
    have hL : u.inv.comp (fderiv ℝ F (φ₀.symm w)).toLinearMap = LinearMap.id := by rw [← hu]; exact u.inv_val
    have hx := LinearMap.congr_fun hL x; have hy := LinearMap.congr_fun hL y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]; exact congrArg u.inv hxy
  let Az : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ F (φ₀.symm w)).toLinearMap hbijz).toContinuousLinearEquiv
  have hFz : ContDiffAt ℝ ∞ (φ₀ : E → E) (φ₀.symm w) := hF.contDiffAt (hU.mem_nhds hzV.2.1)
  have hfd : HasFDerivAt (φ₀ : E → E) (Az : E →L[ℝ] E) (φ₀.symm w) := (hFz.differentiableAt (by simp)).hasFDerivAt
  exact (φ₀.contDiffAt_symm hw.1 hfd hFz).contDiffWithinAt

/-- Local inverse data for `Ψ : S × ℝ → IntManifold d M` around `(p₀, 0)`. -/
private structure LocalLevelInverse {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
    (Ψ : S × ℝ → IntManifold d M) (p₀ : S) where
  src : Set (S × ℝ)
  tgt : Set (IntManifold d M)
  inv : IntManifold d M → S × ℝ
  open_src : IsOpen src
  open_tgt : IsOpen tgt
  mem_src : (p₀, (0 : ℝ)) ∈ src
  src_sub : src ⊆ Set.univ ×ˢ Ioo (-1 : ℝ) 1
  maps_src : ∀ q ∈ src, Ψ q ∈ tgt ∧ inv (Ψ q) = q
  maps_tgt : ∀ x ∈ tgt, inv x ∈ src ∧ Ψ (inv x) = x
  smooth_inv : ContMDiffOn (𝓡 (d + 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ inv tgt

private def submersionDataOfBox {G : M → ℝ} {c : ℝ}
    {p₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)}
    (B : SubmersionBox d G c p₀) :
    Transversality.ManifoldSubmersionData (d + 1) 1 (toEuclid1 d G) (levelTarget c) p₀ where
  cM := B.cM
  cN := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 1))
  hcM := B.hcM
  hcN := chart_mem_atlas _ (levelTarget c)
  hxM := B.hxM
  hyN := mem_univ _
  d :=
    { π := B.dsub.π, ψ := B.dsub.ψ, mem_source := B.dsub.mem_source
      source_subset := fun v hv ↦
        ⟨B.dsub.source_subset hv, by simp [B.cM.map_target (B.dsub.source_subset hv)]⟩
      eq_pair := B.dsub.eq_pair, contDiffOn_symm := B.dsub.contDiffOn_symm }

private lemma exists_localLevelInverse {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G)
    {c : ℝ} (hreg : Transversality.IsManifoldRegularValue (d + 1) 1 (toEuclid1 d G) (levelTarget c))
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
      SubmersionBox d G c x₀))
    (p₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c))
    (hpos : 0 < (L.map (fun B ↦ B.2.beta p₀.1)).sum) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin d))
        (Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) :=
      Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
        (contMDiff_toEuclid1 hG) hreg
    Nonempty (LocalLevelInverse (fun q : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c) × ℝ ↦
      levelPush d L q.2 q.1.1) p₀) := by
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S :=
    Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  have _ : IsManifold (𝓡 d) ∞ S :=
    Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  have hvalS : ContMDiff (𝓡 d) (𝓡 (d + 1)) ∞ (Subtype.val : S → IntManifold d M) :=
    Transversality.contMDiff_manifoldRegularLevelSet_val (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  let Ψ : S × ℝ → IntManifold d M := fun q ↦ levelPush d L q.2 q.1.1
  have hΨ_smooth : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ Ψ (Set.univ ×ˢ Ioo (-1 : ℝ) 1) :=
    (contMDiffOn_levelPush hG L).comp
      (contMDiff_snd.contMDiffOn.prodMk (hvalS.comp contMDiff_fst).contMDiffOn)
      fun _ hq ↦ ⟨hq.2, mem_univ _⟩
  let B := Classical.choice (exists_submersionBox hG hreg p₀)
  let D₀ := submersionDataOfBox B
  let eS : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d)) := Transversality.manifoldRegularLevelSetChart p₀ D₀
  have heS_atlas : eS ∈ atlas (EuclideanSpace ℝ (Fin d)) S := ⟨p₀, D₀, rfl⟩
  have hp₀_eS : p₀ ∈ eS.source := ⟨B.hxM, B.dsub.mem_source⟩
  let u₀ : EuclideanSpace ℝ (Fin d) := eS p₀
  have hcM_max := IsManifold.subset_maximalAtlas (I := 𝓡 (d + 1)) (n := ∞) B.hcM
  have hψ_smooth : ContDiffOn ℝ ∞ B.dsub.ψ B.dsub.ψ.source :=
    (B.dsub.π.contDiff.contDiffOn.prodMk
      ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_toEuclid1 hG).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hcM_max))).mono B.dsub.source_subset)).congr B.dsub.eq_pair
  let pack : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ (z.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ z.2))
  let unpack : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun z ↦ (z.1, z.2 0)
  have hpack_cd : ContDiff ℝ ∞ pack :=
    contDiff_fst.prodMk ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ contDiff_snd))
  have hunpack_cd : ContDiff ℝ ∞ unpack :=
    contDiff_fst.prodMk ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  -- Local Euclidean representation `F(u, t) = unpack (B.dsub.ψ (B.cM (Ψ (eS.symm u, t))))`.
  let F : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun z ↦ unpack (B.dsub.ψ (B.cM (Ψ (eS.symm z.1, z.2))))
  let W_dom : Set (S × ℝ) := (eS.source ×ˢ Ioo (-1 : ℝ) 1) ∩ Ψ ⁻¹' B.boxOpen
  have hW_open : IsOpen W_dom :=
    (hΨ_smooth.continuousOn.mono fun _ h ↦ ⟨mem_univ _, h.2⟩).isOpen_inter_preimage
      (eS.open_source.prod isOpen_Ioo) B.isOpen_boxOpen
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (eS.target ×ˢ Ioo (-1 : ℝ) 1) ∩ (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (eS.symm z.1, z.2)) ⁻¹' W_dom
  have hU_open : IsOpen U :=
    ((eS.continuousOn_invFun.comp continuous_fst.continuousOn fun _ hz ↦ hz.1).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (eS.open_target.prod isOpen_Ioo) hW_open
  have haU : (u₀, (0 : ℝ)) ∈ U := by
    refine ⟨⟨eS.map_source hp₀_eS, by norm_num, by norm_num⟩, ?_⟩
    have hEq : eS.symm u₀ = p₀ := eS.left_inv hp₀_eS
    change (eS.symm u₀, (0 : ℝ)) ∈ W_dom
    rw [hEq]; refine ⟨⟨hp₀_eS, by norm_num, by norm_num⟩, ?_⟩
    change levelPush d L 0 p₀.1 ∈ B.boxOpen; rw [levelPush_zero]; exact B.mem_coreOpen.1
  have hF_smooth : ContDiffOn ℝ ∞ F U := by
    have heS_symm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ eS.symm eS.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas heS_atlas)
    have hprod_in : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (eS.symm z.1, z.2)) U :=
      (heS_symm.comp contMDiff_fst.contMDiffOn fun _ hz ↦ hz.1.1).prodMk contMDiff_snd.contMDiffOn
    have hΨU : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ (fun z ↦ Ψ (eS.symm z.1, z.2)) U :=
      hΨ_smooth.comp hprod_in fun _ hz ↦ ⟨mem_univ _, hz.1.2⟩
    have hcMU : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ (fun z ↦ B.cM (Ψ (eS.symm z.1, z.2))) U :=
      (contMDiffOn_of_mem_maximalAtlas hcM_max).comp hΨU fun _ hz ↦ hz.2.2.1
    have hcMU_cd : ContDiffOn ℝ ∞ (fun z ↦ B.cM (Ψ (eS.symm z.1, z.2))) U := fun z hz ↦ by
      have h := contMDiffWithinAt_iff.mp (hcMU z hz)
      simpa [chartAt_self_eq, Function.comp_def] using h.2
    exact hunpack_cd.comp_contDiffOn (hψ_smooth.comp hcMU_cd fun _ hz ↦ hz.2.2.2.1)
  -- Block upper-triangular derivative of `F` at `(u₀, 0)` is injective.
  have hFAt : DifferentiableAt ℝ F (u₀, 0) := (hF_smooth.contDiffAt (hU_open.mem_nhds haU)).differentiableAt (by simp)
  have hFu0 : ∀ u ∈ eS.target, (u, levelTarget c) ∈ B.dsub.ψ.target → F (u, 0) = (u, c) := fun u _ hmem ↦ by
    have hval : (eS.symm u).1 = B.cM.symm (B.dsub.ψ.symm (u, levelTarget c)) := by
      change (if h : (u, levelTarget c) ∈ B.dsub.ψ.target then _ else p₀).1 = _; rw [dif_pos hmem]; rfl
    have hsrc := B.dsub.source_subset (B.dsub.ψ.map_target hmem)
    change unpack (B.dsub.ψ (B.cM (levelPush d L 0 (eS.symm u).1))) = (u, c)
    rw [levelPush_zero, hval, B.cM.right_inv hsrc, B.dsub.ψ.right_inv hmem]
  have hhoriz : ∀ v : EuclideanSpace ℝ (Fin d), fderiv ℝ F (u₀, 0) (v, 0) = (v, 0) := fun v ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin d) × ℝ := fun s ↦ (u₀ + s • v, (0 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ ↦ u₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀
    have hline : HasDerivAt γ (v, (0 : ℝ)) 0 := h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hFd : HasFDerivAt F (fderiv ℝ F (u₀, 0)) (γ 0) := by simpa [γ] using hFAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (u₀ + s • v, 0)) (fderiv ℝ F (u₀, 0) (v, 0)) 0 :=
      hFd.comp_hasDerivAt (0 : ℝ) hline
    have hev : (fun s : ℝ ↦ F (u₀ + s • v, 0)) =ᶠ[𝓝 0] fun s : ℝ ↦ (u₀ + s • v, c) := by
      have hmem : ∀ᶠ s : ℝ in 𝓝 0, u₀ + s • v ∈ eS.target :=
        h1.continuousAt.eventually (eS.open_target.mem_nhds (by simpa using eS.map_source hp₀_eS))
      filter_upwards [hmem] with s hs
      exact hFu0 (u₀ + s • v) hs hs
    have h2 : HasDerivAt (fun s : ℝ ↦ (u₀ + s • v, c)) (v, (0 : ℝ)) 0 :=
      h1.prodMk (hasDerivAt_const (0 : ℝ) c)
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique h2
  have hvert : (fderiv ℝ F (u₀, 0) (0, 1)).2 = (L.map (fun B ↦ B.2.beta p₀.1)).sum := by
    have hline : HasDerivAt (fun t : ℝ ↦ (u₀, t)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) u₀).prodMk (hasDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (fun t : ℝ ↦ (F (u₀, t)).2) (fderiv ℝ F (u₀, 0) (0, 1)).2 0 :=
      (hFAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).snd
    have hev : (fun t : ℝ ↦ (F (u₀, t)).2) =ᶠ[𝓝 0] fun t : ℝ ↦ G (levelPush d L t p₀.1).val.1 := by
      filter_upwards [hline.continuousAt.eventually (hU_open.mem_nhds haU)] with t ht
      have hbox : levelPush d L t p₀.1 ∈ B.boxOpen := by
        have h := ht.2.2; change levelPush d L t (eS.symm u₀).1 ∈ B.boxOpen at h; rwa [eS.left_inv hp₀_eS] at h
      change (B.dsub.ψ (B.cM (levelPush d L t (eS.symm u₀).1))).2 0 = G (levelPush d L t p₀.1).val.1
      rw [eS.left_inv hp₀_eS, B.dsub.eq_pair (B.cM _) hbox.2.1]; simp [B.cM.left_inv hbox.1, toEuclid1]
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_G_levelPush hG L p₀.1)
  have hinj : Injective (fderiv ℝ F (u₀, 0)) := by
    intro a b hab
    suffices ∀ z : EuclideanSpace ℝ (Fin d) × ℝ, fderiv ℝ F (u₀, 0) z = 0 → z = 0 from
      sub_eq_zero.mp (this (a - b) (by rw [map_sub, hab, sub_self]))
    rintro ⟨v, s⟩ hz
    have hdecomp : (v, s) = (v, (0 : ℝ)) + s • ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, hhoriz v] at hz
    have hs0 : s = 0 := by
      have h2 := congrArg Prod.snd hz
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add, Prod.snd_zero, hvert] at h2
      exact (mul_eq_zero.mp h2).resolve_right hpos.ne'
    subst hs0; simp only [zero_smul, add_zero] at hz; exact Prod.ext (congrArg Prod.fst hz) rfl
  -- Apply smooth IFT to `F` at `(u₀, 0)` and transport back to `S × ℝ` and `IntManifold d M`.
  obtain ⟨φ, haφ, hφU, hφF, hφ_symm⟩ := exists_smooth_localDiffeo hU_open hF_smooth haU hinj
  let tgt₀ : Set (IntManifold d M) := B.boxOpen ∩ (fun x ↦ unpack (B.dsub.ψ (B.cM x))) ⁻¹' φ.target
  have htgt₀_open : IsOpen tgt₀ :=
    (hunpack_cd.continuous.comp_continuousOn (B.dsub.ψ.continuousOn_toFun.comp
      (B.cM.continuousOn_toFun.mono fun _ h ↦ h.1) fun _ h ↦ h.2.1)).isOpen_inter_preimage B.isOpen_boxOpen φ.open_target
  let inv₀ : IntManifold d M → S × ℝ := fun x ↦
    let z := φ.symm (unpack (B.dsub.ψ (B.cM x)))
    (eS.symm z.1, z.2)
  let src₀ : Set (S × ℝ) := (eS.source ×ˢ Ioo (-1 : ℝ) 1) ∩ (fun q : S × ℝ ↦ (eS q.1, q.2)) ⁻¹' φ.source
  have hsrc₀_open : IsOpen src₀ :=
    ((eS.continuousOn_toFun.comp continuous_fst.continuousOn fun _ h ↦ h.1).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (eS.open_source.prod isOpen_Ioo) φ.open_source
  have hmaps_src₀ : ∀ q ∈ src₀, Ψ q ∈ tgt₀ ∧ inv₀ (Ψ q) = q := by
    rintro ⟨p, t⟩ ⟨⟨hp, _⟩, hφmem⟩
    have hUmem : (eS p, t) ∈ U := hφU hφmem
    have hp_eq : eS.symm (eS p) = p := eS.left_inv hp
    have hΨbox : Ψ (p, t) ∈ B.boxOpen := by
      have h : levelPush d L t (eS.symm (eS p)).1 ∈ B.boxOpen := hUmem.2.2
      rwa [hp_eq] at h
    have hFeq : unpack (B.dsub.ψ (B.cM (Ψ (p, t)))) = φ (eS p, t) := by
      rw [hφF (eS p, t) hφmem]
      change unpack (B.dsub.ψ (B.cM (Ψ (p, t)))) = unpack (B.dsub.ψ (B.cM (Ψ (eS.symm (eS p), t))))
      rw [hp_eq]
    refine ⟨⟨hΨbox, by change unpack (B.dsub.ψ (B.cM (Ψ (p, t)))) ∈ φ.target; rw [hFeq]; exact φ.map_source hφmem⟩, ?_⟩
    change (eS.symm (φ.symm (unpack (B.dsub.ψ (B.cM (Ψ (p, t)))))).1,
      (φ.symm (unpack (B.dsub.ψ (B.cM (Ψ (p, t)))))).2) = (p, t)
    rw [hFeq, φ.left_inv hφmem, hp_eq]
  have hmaps_tgt₀ : ∀ x ∈ tgt₀, inv₀ x ∈ src₀ ∧ Ψ (inv₀ x) = x := fun x ⟨hbox, hxtgt⟩ ↦ by
    set z := φ.symm (unpack (B.dsub.ψ (B.cM x)))
    have hzφ : z ∈ φ.source := φ.map_target hxtgt
    have hzU : z ∈ U := hφU hzφ
    have hz1 : eS.symm z.1 ∈ eS.source := eS.map_target hzU.1.1
    have hsrc_in : inv₀ x ∈ src₀ := ⟨⟨hz1, hzU.1.2⟩, by change (eS (eS.symm z.1), z.2) ∈ φ.source; rwa [eS.right_inv hzU.1.1]⟩
    have hΨbox : Ψ (inv₀ x) ∈ B.boxOpen := hzU.2.2
    have hEq1 : unpack (B.dsub.ψ (B.cM (Ψ (inv₀ x)))) = unpack (B.dsub.ψ (B.cM x)) := by
      change F z = unpack (B.dsub.ψ (B.cM x)); rw [← hφF z hzφ, φ.right_inv hxtgt]
    have hEq2 : B.dsub.ψ (B.cM (Ψ (inv₀ x))) = B.dsub.ψ (B.cM x) := by
      refine Prod.ext (congrArg (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _) hEq1) ?_
      ext i; rw [Subsingleton.elim i 0]; exact congrArg (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → _) hEq1
    have hEq3 : B.cM (Ψ (inv₀ x)) = B.cM x := by
      have := congrArg B.dsub.ψ.symm hEq2
      rwa [B.dsub.ψ.left_inv hΨbox.2.1, B.dsub.ψ.left_inv hbox.2.1] at this
    have hEq4 : Ψ (inv₀ x) = x := by
      have := congrArg B.cM.symm hEq3
      rwa [B.cM.left_inv hΨbox.1, B.cM.left_inv hbox.1] at this
    exact ⟨hsrc_in, hEq4⟩
  have hsmooth_inv : ContMDiffOn (𝓡 (d + 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ inv₀ tgt₀ := by
    have h1 : ContMDiffOn (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ B.cM tgt₀ :=
      (contMDiffOn_of_mem_maximalAtlas hcM_max).mono fun _ hx ↦ hx.1.1
    have h2 : ContDiffOn ℝ ∞ (fun v ↦ φ.symm (unpack (B.dsub.ψ v))) (B.cM '' tgt₀) :=
      hφ_symm.comp (hunpack_cd.comp_contDiffOn (hψ_smooth.mono fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hx.1.2.1))
        fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hx.2
    have h2M : ContMDiffOn (𝓡 (d + 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ (fun v ↦ φ.symm (unpack (B.dsub.ψ v))) (B.cM '' tgt₀) :=
      fun v hv ↦ contMDiffWithinAt_iff.mpr ⟨h2.continuousOn v hv, by simpa [chartAt_self_eq, Function.comp_def] using h2 v hv⟩
    have h3 : ContMDiffOn (𝓡 (d + 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ φ.symm (unpack (B.dsub.ψ (B.cM x)))) tgt₀ :=
      h2M.comp h1 (mapsTo_image _ _)
    have heS_symm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ eS.symm eS.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas heS_atlas)
    exact (heS_symm.comp (contMDiff_fst.comp_contMDiffOn h3) fun _ hx ↦ (hφU (φ.map_target hx.2)).1.1).prodMk
      (contMDiff_snd.comp_contMDiffOn h3)
  exact ⟨⟨src₀, tgt₀, inv₀, hsrc₀_open, htgt₀_open, ⟨⟨hp₀_eS, by norm_num, by norm_num⟩, haφ⟩,
    fun _ hq ↦ ⟨mem_univ _, hq.1.2⟩, hmaps_src₀, hmaps_tgt₀, hsmooth_inv⟩⟩

/-! ### 2. Compactness Tube Lemma for Uniform Two-Sided Width -/

private lemma exists_uniform_level_width {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
    {Ψ : S × ℝ → IntManifold d M}
    (hΨ_cont : ContinuousOn Ψ (Set.univ ×ˢ Ioo (-1 : ℝ) 1))
    (hΨ0_inj : Injective (fun p : S ↦ Ψ (p, 0)))
    (hloc : ∀ p : S, Nonempty (LocalLevelInverse Ψ p)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      InjOn Ψ (Set.univ ×ˢ Ioo (-ε) ε) ∧
      ∀ q : S × ℝ, q.2 ∈ Ioo (-ε) ε → ∃ p : S, ∃ L₀ : LocalLevelInverse Ψ p, q ∈ L₀.src := by
  let L : ∀ p : S, LocalLevelInverse Ψ p := fun p ↦ Classical.choice (hloc p)
  have hnbhd : ∀ p : S, ∃ (U : Set S) (δ : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < δ ∧ δ < 1 ∧
      U ×ˢ Ioo (-δ) δ ⊆ (L p).src := fun p ↦ by
    obtain ⟨U, V, hU, hV, hpU, h0V, hUV⟩ := isOpen_prod_iff.mp (L p).open_src p 0 (L p).mem_src
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hV 0 h0V
    refine ⟨U, min (δ / 2) (1 / 2), hU, hpU, lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun ⟨q, t⟩ ⟨hqU, ht⟩ ↦ hUV ⟨hqU, hδ_sub ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_left (δ / 2) (1 / 2)], by linarith [ht.2, min_le_left (δ / 2) (1 / 2)]⟩
  choose U δ hU_open hpU hδ_pos hδ_lt1 hUδ_sub using hnbhd
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun p _ ↦ mem_iUnion.mpr ⟨p, hpU p⟩
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · intro q _; exact ((by simpa using hs_cov (mem_univ q.1) : q.1 ∈ (∅ : Set S))).elim
    · intro q _; exact ((by simpa using hs_cov (mem_univ q.1) : q.1 ∈ (∅ : Set S))).elim
  · let ε₁ : ℝ := s.inf' hs_ne δ
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hδ_pos p
    have hε₁_lt1 : ε₁ < 1 := by
      obtain ⟨p₀, hp₀⟩ := hs_ne; exact (Finset.inf'_le δ hp₀).trans_lt (hδ_lt1 p₀)
    have hcov₁ : ∀ q : S × ℝ, q.2 ∈ Ioo (-ε₁) ε₁ → ∃ p : S, q ∈ (L p).src := fun q hq ↦ by
      obtain ⟨p, hps, hqp⟩ := mem_iUnion₂.mp (hs_cov (mem_univ q.1))
      have hle := Finset.inf'_le δ hps
      exact ⟨p, hUδ_sub p ⟨hqp, ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩⟩
    suffices h_inj : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ InjOn Ψ (Set.univ ×ˢ Ioo (-ε) ε) by
      obtain ⟨ε, hε_pos, hε_le, hinj⟩ := h_inj
      refine ⟨ε, hε_pos, hε_le.trans_lt hε₁_lt1, hinj, fun q hq ↦ ?_⟩
      obtain ⟨p, hqp⟩ := hcov₁ q ⟨by linarith [hq.1], by linarith [hq.2]⟩
      exact ⟨p, L p, hqp⟩
    by_contra h_no; push Not at h_no
    have h_pair : ∀ k : ℕ, ∃ a b : S × ℝ,
        |a.2| < min ε₁ (1 / ((k : ℝ) + 1)) ∧ |b.2| < min ε₁ (1 / ((k : ℝ) + 1)) ∧
        Ψ a = Ψ b ∧ a ≠ b := fun k ↦ by
      have hr : 0 < min ε₁ (1 / ((k : ℝ) + 1)) := lt_min hε₁_pos (by positivity)
      have hnot := h_no _ hr (min_le_left _ _); unfold Set.InjOn at hnot; push Not at hnot
      obtain ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, heq, hne⟩ := hnot
      exact ⟨a, b, abs_lt.mpr ha, abs_lt.mpr hb, heq, hne⟩
    choose a b ha_lt hb_lt hab_eq hab_ne using h_pair
    let F : Filter (S × S) := Filter.map (fun k : ℕ ↦ ((a k).1, (b k).1)) atTop
    have : F.NeBot := Filter.map_neBot
    obtain ⟨⟨x, y⟩, _, hcl⟩ := isCompact_univ.exists_clusterPt (f := F) (by simp)
    have hfreq : ∀ {N : Set (S × S)}, N ∈ 𝓝 (x, y) → ∀ K : ℕ,
        ∃ k : ℕ, K ≤ k ∧ ((a k).1, (b k).1) ∈ N := fun {N} hN K ↦ by
      have h1 : ∃ᶠ z in F, z ∈ N := hcl.frequently hN
      have h2 : ∃ᶠ k : ℕ in atTop, ((a k).1, (b k).1) ∈ N := by simpa [F, Filter.frequently_map] using h1
      exact (Filter.frequently_atTop.mp h2) K
    have hxy : x = y := by
      by_contra hne
      obtain ⟨Nx, Ny, hNx, hNy, hxNx, hyNy, hdisj⟩ := t2_separation (fun h ↦ hne (hΨ0_inj h))
      have hpx := hΨ_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) hNx
      have hpy := hΨ_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) hNy
      obtain ⟨Ux, Vx, hUx, hVx, hxUx, h0Vx, hUVx⟩ :=
        isOpen_prod_iff.mp hpx x 0 ⟨⟨mem_univ _, by norm_num, by norm_num⟩, hxNx⟩
      obtain ⟨Uy, Vy, hUy, hVy, hyUy, h0Vy, hUVy⟩ :=
        isOpen_prod_iff.mp hpy y 0 ⟨⟨mem_univ _, by norm_num, by norm_num⟩, hyNy⟩
      obtain ⟨δx, hδx, hδx_sub⟩ := Metric.isOpen_iff.mp hVx 0 h0Vx
      obtain ⟨δy, hδy, hδy_sub⟩ := Metric.isOpen_iff.mp hVy 0 h0Vy
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hδx hδy)
      obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds (hUx.mem_nhds hxUx) (hUy.mem_nhds hyUy)) K
      have h1k : 1 / ((k : ℝ) + 1) < min δx δy :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkK)) hK
      have hak : (a k).2 ∈ Vx := hδx_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (ha_lt k).trans_le (min_le_right _ _) |>.trans (h1k.trans_le (min_le_left _ _)))
      have hbk : (b k).2 ∈ Vy := hδy_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (hb_lt k).trans_le (min_le_right _ _) |>.trans (h1k.trans_le (min_le_right _ _)))
      exact Set.disjoint_left.mp hdisj (hUVx ⟨hkx, hak⟩).2 (hab_eq k ▸ (hUVy ⟨hky, hbk⟩).2)
    subst hxy
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (hδ_pos x)
    obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds ((hU_open x).mem_nhds (hpU x)) ((hU_open x).mem_nhds (hpU x))) K
    have h1k : 1 / ((k : ℝ) + 1) < δ x :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkK)) hK
    have ha_src : a k ∈ (L x).src := hUδ_sub x ⟨hkx, abs_lt.mp (((ha_lt k).trans_le (min_le_right _ _)).trans h1k)⟩
    have hb_src : b k ∈ (L x).src := hUδ_sub x ⟨hky, abs_lt.mp (((hb_lt k).trans_le (min_le_right _ _)).trans h1k)⟩
    have heq := congrArg (L x).inv (hab_eq k)
    rw [((L x).maps_src _ ha_src).2, ((L x).maps_src _ hb_src).2] at heq; exact hab_ne k heq

/-! ### 3. Main Theorem: `TwoSidedCollarData` Around a Regular Interior Level Set -/

/-- **Regular Interior Level-Set Two-Sided Collar Theorem:**
Given a `C^∞` function `G : M → ℝ` on a compact Hausdorff `(d + 1)`-manifold with boundary `M`,
and a regular value `c` of `G|_{int(M)}` not attained on `∂M`, the level set `S = G⁻¹(c)`
admits a `TwoSidedCollarData d S M` with `P_lo = {G ≤ c}`, `P_hi = {c ≤ G}`, and
`(D.ψ (p, 1)).1 = p.1.val.1`. -/
theorem exists_twoSidedCollar_of_regularLevel [CompactSpace M]
    {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {c : ℝ}
    (hbdy : ∀ x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary M, G x ≠ c)
    (hreg : Transversality.IsManifoldRegularValue (d + 1) 1 (toEuclid1 d G) (levelTarget c)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin d))
        (Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) :=
      Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
        (contMDiff_toEuclid1 hG) hreg
    letI : IsManifold (𝓡 d) ∞
        (Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) :=
      Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
        (contMDiff_toEuclid1 hG) hreg
    ∃ D : TwoSidedCollarData d
        (Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) M,
      D.P_lo = {x : M | G x ≤ c} ∧
      D.P_hi = {x : M | c ≤ G x} ∧
      ∀ p : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
        (D.ψ ⟨(p, mkHalfClamped 1), by
          change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1 = p.1.val.1 := by
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S :=
    Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  have _ : IsManifold (𝓡 d) ∞ S :=
    Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  have _ : CompactSpace S := compactSpace_regularLevel hG.continuous hbdy
  obtain ⟨L, hL⟩ := exists_levelPush_cover hG hbdy hreg
  have hvalS : ContMDiff (𝓡 d) (𝓡 (d + 1)) ∞ (Subtype.val : S → IntManifold d M) :=
    Transversality.contMDiff_manifoldRegularLevelSet_val (Nat.succ_le_succ (Nat.zero_le d))
      (contMDiff_toEuclid1 hG) hreg
  let Ψ : S × ℝ → IntManifold d M := fun q ↦ levelPush d L q.2 q.1.1
  have hΨ_smooth : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ Ψ (Set.univ ×ˢ Ioo (-1 : ℝ) 1) :=
    (contMDiffOn_levelPush hG L).comp
      (contMDiff_snd.contMDiffOn.prodMk (hvalS.comp contMDiff_fst).contMDiffOn)
      fun _ hq ↦ ⟨hq.2, mem_univ _⟩
  have hloc : ∀ p : S, Nonempty (LocalLevelInverse Ψ p) :=
    fun p ↦ exists_localLevelInverse hG hreg L p (hL p).1
  obtain ⟨ε, hε0, hε1, hinj, hcov⟩ := exists_uniform_level_width hΨ_smooth.continuousOn
    (fun p q h ↦ Subtype.ext (by simpa [Ψ, levelPush_zero] using h)) hloc
  -- Open image `U_int ⊆ IntManifold d M` and `U ⊆ M`.
  let U_int : Set (IntManifold d M) := Ψ '' (Set.univ ×ˢ Ioo (-ε) ε)
  have hU_int_open : IsOpen U_int := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, ⟨_, hqε⟩, rfl⟩
    obtain ⟨p₀, L₀, hqL⟩ := hcov q hqε
    have hV_open : IsOpen (L₀.tgt ∩ L₀.inv ⁻¹' (Set.univ ×ˢ Ioo (-ε) ε)) :=
      L₀.smooth_inv.continuousOn.isOpen_inter_preimage L₀.open_tgt (isOpen_univ.prod isOpen_Ioo)
    refine Filter.mem_of_superset (hV_open.mem_nhds ⟨(L₀.maps_src q hqL).1, by
      rw [mem_preimage, (L₀.maps_src q hqL).2]; exact ⟨mem_univ _, hqε⟩⟩) ?_
    rintro x ⟨hxt, hxε⟩; exact ⟨L₀.inv x, hxε, (L₀.maps_tgt x hxt).2⟩
  let hE := EmptyBdyClosed.toHomeomorph (d := d) (M := intOpen d M) (hbdy := boundary_intOpen d M)
  have hU_open : IsOpen ((fun x : IntManifold d M ↦ x.val.1) '' U_int) := by
    have hEq : (fun x : IntManifold d M ↦ x.val.1) '' U_int = Subtype.val '' (hE '' U_int) := by
      ext y; simp [hE, EmptyBdyClosed.toHomeomorph]
    rw [hEq]; exact (intOpen d M).isOpen.isOpenMap_subtype_val _ (hE.isOpenMap _ hU_int_open)
  let U : Opens M := ⟨(fun x : IntManifold d M ↦ x.val.1) '' U_int, hU_open⟩
  -- Construct the smooth diffeomorphism `seamOpen S ≃ₘ^∞ U`.
  let toF : seamOpen S → U := fun q ↦
    let t := ε * (q.1.2.1 0 - 1)
    have ht : t ∈ Ioo (-ε) ε := ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩
    ⟨(Ψ (q.1.1, t)).val.1, Ψ (q.1.1, t), ⟨(q.1.1, t), ⟨mem_univ _, ht⟩, rfl⟩, rfl⟩
  have htoF_inj : Injective toF := fun q₁ q₂ hEq ↦ by
    have hInt : Ψ (q₁.1.1, ε * (q₁.1.2.1 0 - 1)) = Ψ (q₂.1.1, ε * (q₂.1.2.1 0 - 1)) :=
      EmptyBdyClosed.ext (Subtype.ext (congrArg (Subtype.val : U → M) hEq))
    have hq := hinj ⟨mem_univ _, by nlinarith [q₁.2.1], by nlinarith [q₁.2.2]⟩
      ⟨mem_univ _, by nlinarith [q₂.2.1], by nlinarith [q₂.2.2]⟩ hInt
    apply Subtype.ext; refine Prod.ext (congrArg (Prod.fst : S × ℝ → S) hq) ?_
    ext i; rw [Subsingleton.elim i 0]
    have h2 : ε * (q₁.1.2.1 0 - 1) = ε * (q₂.1.2.1 0 - 1) := congrArg (Prod.snd : S × ℝ → ℝ) hq
    have := mul_left_cancel₀ hε0.ne' h2; linarith
  have htoF_surj : Surjective toF := fun ⟨y, x, ⟨⟨p, t⟩, ⟨_, ht⟩, hΨx⟩, hxy⟩ ↦ by
    have h1 : 0 < 1 + t / ε ∧ 1 + t / ε < 2 := by
      constructor
      · have : -1 < t / ε := (lt_div_iff₀ hε0).mpr (by linarith [ht.1]); linarith
      · have : t / ε < 1 := (div_lt_iff₀ hε0).mpr (by linarith [ht.2]); linarith
    refine ⟨⟨(p, mkHalfClamped (1 + t / ε)), by
      change 0 < (mkHalfClamped (1 + t / ε)).1 0 ∧ (mkHalfClamped (1 + t / ε)).1 0 < 2
      rw [mkHalfClamped_val_zero, max_eq_left h1.1.le]; exact h1⟩, Subtype.ext ?_⟩
    change (Ψ (p, ε * ((mkHalfClamped (1 + t / ε)).1 0 - 1))).val.1 = y
    rw [mkHalfClamped_val_zero, max_eq_left h1.1.le, show ε * (1 + t / ε - 1) = t by field_simp; ring, hΨx]
    exact hxy
  let eU := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  have htoF_smooth : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ toF := by
    rw [BoundaryCollar.contMDiff_opens_iff]
    have hmap : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : seamOpen S ↦ (q.1.1, ε * (q.1.2.1 0 - 1))) :=
      (contMDiff_fst.comp contMDiff_subtype_val).prodMk
        (contMDiff_const.mul ((contMDiff_halfCoord.comp (contMDiff_snd.comp contMDiff_subtype_val)).sub contMDiff_const))
    have hΨm : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞
        (fun q : seamOpen S ↦ Ψ (q.1.1, ε * (q.1.2.1 0 - 1))) :=
      hΨ_smooth.comp_contMDiff hmap fun q ↦ ⟨mem_univ _, by nlinarith [q.2.1, hε1], by nlinarith [q.2.2, hε1]⟩
    change ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun q : seamOpen S ↦ (Ψ (q.1.1, ε * (q.1.2.1 0 - 1))).val.1)
    exact contMDiff_subtype_val.comp (EmptyBdyClosed.contMDiff_to_iff.mp hΨm)
  have hinv_smooth : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ eU.symm := by
    rw [BoundaryCollar.contMDiff_opens_iff]
    intro u
    set q := eU.symm u
    have hEqU : toF q = u := eU.apply_symm_apply u
    have ht : ε * (q.1.2.1 0 - 1) ∈ Ioo (-ε) ε := ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩
    obtain ⟨p₀, L₀, hqL⟩ := hcov (q.1.1, ε * (q.1.2.1 0 - 1)) ht
    let x₀ : IntManifold d M := Ψ (q.1.1, ε * (q.1.2.1 0 - 1))
    have hx₀_eq : x₀.val.1 = u.1 := congrArg Subtype.val hEqU
    let liftU : U → IntManifold d M := fun w ↦ ⟨⟨w.1, by rcases w.2 with ⟨x, _, hEq⟩; rw [← hEq]; exact x.val.2⟩⟩
    have hliftU : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ liftU := by
      rw [EmptyBdyClosed.contMDiff_to_iff, BoundaryCollar.contMDiff_opens_iff]
      exact contMDiff_subtype_val
    let V_open : Set U := liftU ⁻¹' (L₀.tgt ∩ L₀.inv ⁻¹' (Set.univ ×ˢ Ioo (-ε) ε))
    have hV_open : IsOpen V_open :=
      (L₀.smooth_inv.continuousOn.isOpen_inter_preimage L₀.open_tgt (isOpen_univ.prod isOpen_Ioo)).preimage hliftU.continuous
    have huV : u ∈ V_open := by
      have hlu : liftU u = x₀ := EmptyBdyClosed.ext (Subtype.ext hx₀_eq.symm)
      show liftU u ∈ L₀.tgt ∩ L₀.inv ⁻¹' (Set.univ ×ˢ Ioo (-ε) ε); rw [hlu]
      exact ⟨(L₀.maps_src _ hqL).1, by rw [mem_preimage, (L₀.maps_src _ hqL).2]; exact ⟨mem_univ _, ht⟩⟩
    have hcomp : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ (L₀.inv ∘ liftU) V_open :=
      L₀.smooth_inv.comp hliftU.contMDiffOn fun _ hw ↦ hw.1
    have hhalf : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
        (fun w : U ↦ mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε)) V_open :=
      contMDiffOn_mkHalfClamped
        (contMDiffOn_const.add ((contMDiff_snd.comp_contMDiffOn hcomp).div_const ε))
        fun w hw ↦ by
          have h2 : -ε < (L₀.inv (liftU w)).2 := hw.2.2.1
          have : -1 < (L₀.inv (liftU w)).2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
          linarith
    have hloc : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
        (fun w : U ↦ ((L₀.inv (liftU w)).1, mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε))) u :=
      ((contMDiff_fst.comp_contMDiffOn hcomp).prodMk hhalf).contMDiffAt (hV_open.mem_nhds huV)
    refine hloc.congr_of_eventuallyEq (Filter.Eventually.mono (hV_open.mem_nhds huV) fun w hw ↦ ?_)
    have hpair : toF ⟨((L₀.inv (liftU w)).1, mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε)), by
        have hlt1 : -1 < (L₀.inv (liftU w)).2 / ε := (lt_div_iff₀ hε0).mpr (by linarith [hw.2.2.1])
        have hlt2 : (L₀.inv (liftU w)).2 / ε < 1 := (div_lt_iff₀ hε0).mpr (by linarith [hw.2.2.2])
        change 0 < (mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε)).1 0 ∧
          (mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε)).1 0 < 2
        rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩⟩ = w := by
      apply Subtype.ext
      have hlt1 : -1 < (L₀.inv (liftU w)).2 / ε := (lt_div_iff₀ hε0).mpr (by linarith [hw.2.2.1])
      change (Ψ ((L₀.inv (liftU w)).1, ε * ((mkHalfClamped (1 + (L₀.inv (liftU w)).2 / ε)).1 0 - 1))).val.1 = w.1
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith),
        show ε * (1 + (L₀.inv (liftU w)).2 / ε - 1) = (L₀.inv (liftU w)).2 by field_simp; ring,
        Prod.mk.eta, (L₀.maps_tgt (liftU w) hw.1).2]
    exact congrArg Subtype.val ((eU.symm_apply_eq.mpr hpair.symm))
  let ψD : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen S) U ∞ :=
    { toEquiv := eU, contMDiff_toFun := htoF_smooth, contMDiff_invFun := hinv_smooth }
  refine ⟨{
    U := U, ψ := ψD
    P_lo := {x : M | G x ≤ c}, P_hi := {x : M | c ≤ G x}
    isClosed_lo := isClosed_le hG.continuous continuous_const
    isClosed_hi := isClosed_le continuous_const hG.continuous
    union_eq := by ext x; simp [le_total]
    U_disj_bdy := Set.disjoint_left.mpr fun _ hx hb ↦ by rcases hx with ⟨x, _, rfl⟩; exact x.val.2 hb
    mem_lo_iff := fun q ↦ by
      have ht : ε * (q.1.2.1 0 - 1) ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [q.2.1, hε1], by nlinarith [q.2.2, hε1]⟩
      change G (Ψ (q.1.1, ε * (q.1.2.1 0 - 1))).val.1 ≤ c ↔ q.1.2.1 0 ≤ 1
      rw [(hL q.1.1).2 _ ht |>.2]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    mem_hi_iff := fun q ↦ by
      have ht : ε * (q.1.2.1 0 - 1) ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [q.2.1, hε1], by nlinarith [q.2.2, hε1]⟩
      change c ≤ G (Ψ (q.1.1, ε * (q.1.2.1 0 - 1))).val.1 ↔ 1 ≤ q.1.2.1 0
      rw [(hL q.1.1).2 _ ht |>.1]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    inter_eq := by
      ext x; constructor
      · rintro ⟨hle, hge⟩
        have hEq : G x = c := le_antisymm hle hge
        let p : S := ⟨⟨⟨x, fun hb ↦ hbdy x hb hEq⟩⟩, by ext i; rw [Subsingleton.elim i 0]; exact hEq⟩
        refine ⟨p, ?_⟩
        change (Ψ (p, ε * ((mkHalfClamped 1).1 0 - 1))).val.1 = x
        simp [mkHalfClamped_val_zero, Ψ, levelPush_zero, p]
      · rintro ⟨p, rfl⟩
        have hEq : (Ψ (p, ε * ((mkHalfClamped 1).1 0 - 1))).val.1 = p.1.val.1 := by
          simp [mkHalfClamped_val_zero, Ψ, levelPush_zero]
        have hGp : G p.1.val.1 = c := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) p.2
        change G (Ψ (p, ε * ((mkHalfClamped 1).1 0 - 1))).val.1 ≤ c ∧
          c ≤ G (Ψ (p, ε * ((mkHalfClamped 1).1 0 - 1))).val.1
        rw [hEq, hGp]; exact ⟨le_rfl, le_rfl⟩ },
    rfl, rfl, fun p ↦ by
      change (Ψ (p, ε * ((mkHalfClamped 1).1 0 - 1))).val.1 = p.1.val.1
      simp [mkHalfClamped_val_zero, Ψ, levelPush_zero]⟩

end RegularLevelCollar

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
