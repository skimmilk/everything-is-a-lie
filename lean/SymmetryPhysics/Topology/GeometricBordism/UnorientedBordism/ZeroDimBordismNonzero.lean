/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.OneManifoldArc

/-!
# Non-Triviality of the 0-Dimensional Unoriented Bordism Group `𝔑_0(pt)`

Applies `no_compact_t2_single_boundary` to show that a compact Hausdorff smooth 1-manifold with
boundary cannot have a single-point boundary, establishing that `[Unit] ≠ 0` in
`UnorientedBordismGroup 0 PUnit` and hence `Nontrivial (UnorientedBordismGroup 0 PUnit)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold

namespace SymmetryPhysics.Topology.GeometricBordism

/-- A single point `Unit` is not null-bordant in `UnorientedBordismGroup 0 PUnit`. -/
theorem point_ne_zero :
    (UnorientedBordismGroupK.mk pointSingularManifold : UnorientedBordismGroup 0 PUnit) ≠ 0 := by
  intro heq
  obtain ⟨B⟩ := Quotient.exact heq
  let p₀ : B.W := B.leftCollar.bdy ()
  have hbdy_eq : ((𝓡 0).prod (𝓡∂ 1)).boundary B.W = {p₀} := by
    rw [B.boundary_eq]; ext w; constructor
    · rintro (⟨⟨⟩, rfl⟩ | ⟨e, _⟩); exact rfl; exact e.elim
    · rintro rfl; exact Or.inl ⟨(), rfl⟩
  let e₀ : Ico (0 : ℝ) 1 ≃ₜ B.leftCollar.targetOpen :=
    { toFun := fun t ↦ B.leftCollar.toDiffeomorph ⟨((), mkHalf t.1 t.2.1), t.2.2⟩
      invFun := fun w ↦
        ⟨((B.leftCollar.toDiffeomorph.symm w).1.2).1 0,
         ((B.leftCollar.toDiffeomorph.symm w).1.2).2,
         (B.leftCollar.toDiffeomorph.symm w).2⟩
      left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (by
        have h : (⟨((), mkHalf t ht.1), ht.2⟩ : collarOpen Unit) =
            B.leftCollar.toDiffeomorph.symm (B.leftCollar.toDiffeomorph ⟨((), mkHalf t ht.1), ht.2⟩) :=
          (B.leftCollar.toDiffeomorph.left_inv _).symm
        simp [← h])
      right_inv := fun w ↦ by
        have hpair : (⟨((), mkHalf (((B.leftCollar.toDiffeomorph.symm w).1.2).1 0)
            ((B.leftCollar.toDiffeomorph.symm w).1.2).2),
            (B.leftCollar.toDiffeomorph.symm w).2⟩ : collarOpen Unit) =
            B.leftCollar.toDiffeomorph.symm w := by
          ext1; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
        exact (congrArg B.leftCollar.toDiffeomorph hpair).trans (B.leftCollar.toDiffeomorph.right_inv w)
      continuous_toFun := B.leftCollar.toDiffeomorph.continuous.comp
        ((continuous_const.prodMk ((continuous_mkHalfClamped.comp continuous_subtype_val).congr
          fun t ↦ mkHalfClamped_eq_mkHalf t.2.1)).subtype_mk _)
      continuous_invFun := (continuous_halfCoord.comp
        (continuous_snd.comp (continuous_subtype_val.comp B.leftCollar.toDiffeomorph.symm.continuous))).subtype_mk _ }
  let γ₀ : HalfArc B.W p₀ :=
    { T := 1, hT := zero_lt_one
      toFun := fun t ↦ (e₀ t).1
      isOpenEmbedding := B.leftCollar.isOpen_target.isOpenEmbedding_subtypeVal.comp e₀.isOpenEmbedding
      map_zero := by
        change B.leftCollar.val ⟨((), mkHalf 0 le_rfl), _⟩ = B.leftCollar.bdy ()
        exact congrArg B.leftCollar.val (Subtype.ext (Prod.ext rfl mkHalf_zero)) }
  have hrange₀ : Set.range γ₀.toFun = B.leftCollar.target := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; exact (e₀ t).2
    · intro hw; exact ⟨e₀.symm ⟨w, hw⟩, congrArg Subtype.val (e₀.apply_symm_apply ⟨w, hw⟩)⟩
  have hexChart : ∀ q : B.W, q ≠ p₀ → ∃ V : OpenIntervalChart B.W p₀, q ∈ V.carrier := by
    intro q hqp₀
    have hqInt : ((𝓡 0).prod (𝓡∂ 1)).IsInteriorPoint q := by
      rcases ((𝓡 0).prod (𝓡∂ 1)).isInteriorPoint_or_isBoundaryPoint q with hi | hb
      · exact hi
      · have hb' : q ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary B.W := hb
        rw [hbdy_eq, mem_singleton_iff] at hb'
        exact absurd hb' hqp₀
    let c := chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) q
    have hq_src : q ∈ c.source := mem_chart_source _ q
    have hr₀_pos : 0 < (c q).2.1 0 := by
      rw [← isInteriorPoint_halfSpace_iff]
      have h : ((𝓡 0).prod (𝓡∂ 1)) (c q) ∈ interior (range ((𝓡 0).prod (𝓡∂ 1))) := hqInt
      rw [ModelWithCorners.range_prod, interior_prod_eq] at h
      exact h.2
    let r₀ : ℝ := (c q).2.1 0
    let O : Set B.W := c.source ∩ {p₀}ᶜ
    have hOo : IsOpen O := c.open_source.inter isClosed_singleton.isOpen_compl
    have hqO : q ∈ O := ⟨hq_src, hqp₀⟩
    have himg_open : IsOpen (c '' O) := by
      have heq : c '' O = c.target ∩ c.symm ⁻¹' O := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨c.map_source hw.1, by simp [c.left_inv hw.1, hw]⟩
        · rintro ⟨hy, hsy⟩; exact ⟨c.symm y, hsy, c.right_inv hy⟩
      rw [heq]; exact c.continuousOn_invFun.isOpen_inter_preimage c.open_target hOo
    let emb : ℝ → ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1) :=
      fun s ↦ (0, mkHalfClamped s)
    have hemb_cont : Continuous emb := continuous_const.prodMk continuous_mkHalfClamped
    have hemb_r₀ : emb r₀ = c q := by
      refine Prod.ext (by ext i; exact i.elim0) ?_
      ext i; rw [Subsingleton.elim i 0]; simp [emb, r₀, mkHalfClamped_val_zero, max_eq_left (c q).2.2]
    have hpre_open : IsOpen (emb ⁻¹' (c '' O) ∩ Ioi (0 : ℝ)) := (himg_open.preimage hemb_cont).inter isOpen_Ioi
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hpre_open r₀ ⟨⟨q, hqO, hemb_r₀.symm⟩, hr₀_pos⟩
    let embScaled : Ioo (-1 : ℝ) 1 → B.W := fun u ↦ c.symm (emb (r₀ + δ * u.1))
    have hmem_ball : ∀ u : Ioo (-1 : ℝ) 1, r₀ + δ * u.1 ∈ Metric.ball r₀ δ := fun u ↦ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδpos]
      have : |u.1| < 1 := abs_lt.mpr u.2; nlinarith
    have hembScaled_mem : ∀ u : Ioo (-1 : ℝ) 1, embScaled u ∈ O := fun u ↦ by
      obtain ⟨w, hwO, hwc⟩ := (hball (hmem_ball u)).1
      have : embScaled u = w := by simp only [embScaled, ← hwc, c.left_inv hwO.1]
      exact this ▸ hwO
    have hembScaled_tgt : ∀ u : Ioo (-1 : ℝ) 1, emb (r₀ + δ * u.1) ∈ c.target := fun u ↦ by
      obtain ⟨w, hwO, hwc⟩ := (hball (hmem_ball u)).1; exact hwc ▸ c.map_source hwO.1
    let Vcar : Set B.W := Set.range embScaled
    have hVcar_eq : Vcar = O ∩ c ⁻¹' {y | |y.2.1 0 - r₀| < δ} := by
      ext w; constructor
      · rintro ⟨u, rfl⟩
        refine ⟨hembScaled_mem u, ?_⟩
        have hpos : 0 < r₀ + δ * u.1 := (hball (hmem_ball u)).2
        simp only [mem_preimage, mem_ofPred_eq, embScaled, c.right_inv (hembScaled_tgt u), emb,
          mkHalfClamped_val_zero, max_eq_left hpos.le, add_sub_cancel_left, abs_mul, abs_of_pos hδpos]
        have : |u.1| < 1 := abs_lt.mpr u.2; nlinarith
      · rintro ⟨hwO, hdist⟩
        have hu_abs : |((c w).2.1 0 - r₀) / δ| < 1 := by
          rw [abs_div, abs_of_pos hδpos]; exact (div_lt_one hδpos).mpr hdist
        refine ⟨⟨((c w).2.1 0 - r₀) / δ, abs_lt.mp hu_abs⟩, ?_⟩
        have hval : emb (r₀ + δ * (((c w).2.1 0 - r₀) / δ)) = c w := by
          rw [mul_div_cancel₀ _ hδpos.ne', add_sub_cancel]
          refine Prod.ext (by ext i; exact i.elim0) ?_
          ext i; rw [Subsingleton.elim i 0]; simp [emb, mkHalfClamped_val_zero, max_eq_left (c w).2.2]
        simp only [embScaled, hval, c.left_inv hwO.1]
    have hVcar_open : IsOpen Vcar := by
      rw [hVcar_eq]
      have h1 : IsOpen ({y : ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1) | |y.2.1 0 - r₀| < δ}) :=
        isOpen_lt (continuous_abs.comp ((continuous_halfCoord.comp continuous_snd).sub continuous_const)) continuous_const
      have h2 := c.continuousOn_toFun.isOpen_inter_preimage c.open_source h1
      have heq : O ∩ c ⁻¹' {y | |y.2.1 0 - r₀| < δ} = (c.source ∩ c ⁻¹' {y | |y.2.1 0 - r₀| < δ}) ∩ {p₀}ᶜ := by
        ext w; constructor
        · rintro ⟨⟨h1', h2'⟩, h3'⟩; exact ⟨⟨h1', h3'⟩, h2'⟩
        · rintro ⟨⟨h1', h3'⟩, h2'⟩; exact ⟨⟨h1', h2'⟩, h3'⟩
      rw [heq]; exact h2.inter isClosed_singleton.isOpen_compl
    have hVcar_not_p₀ : p₀ ∉ Vcar := fun h ↦ ((hVcar_eq ▸ h).1.2) rfl
    let homeoV : Ioo (-1 : ℝ) 1 ≃ₜ Vcar :=
      { toFun := fun u ↦ ⟨embScaled u, ⟨u, rfl⟩⟩
        invFun := fun w ↦ ⟨((c w.1).2.1 0 - r₀) / δ, abs_lt.mp (by
          have hw' : w.1 ∈ O ∩ c ⁻¹' {y | |y.2.1 0 - r₀| < δ} := by rw [← hVcar_eq]; exact w.2
          rw [abs_div, abs_of_pos hδpos]; exact (div_lt_one hδpos).mpr hw'.2)⟩
        left_inv := fun u ↦ Subtype.ext (by
          have hpos : 0 < r₀ + δ * u.1 := (hball (hmem_ball u)).2
          simp only [embScaled, c.right_inv (hembScaled_tgt u), emb, mkHalfClamped_val_zero,
            max_eq_left hpos.le, add_sub_cancel_left, mul_div_cancel_left₀ _ hδpos.ne'])
        right_inv := fun w ↦ Subtype.ext (by
          have hw' : w.1 ∈ O ∩ c ⁻¹' {y | |y.2.1 0 - r₀| < δ} := by rw [← hVcar_eq]; exact w.2
          have hval : emb (r₀ + δ * (((c w.1).2.1 0 - r₀) / δ)) = c w.1 := by
            rw [mul_div_cancel₀ _ hδpos.ne', add_sub_cancel]
            refine Prod.ext (by ext i; exact i.elim0) ?_
            ext i; rw [Subsingleton.elim i 0]; simp [emb, mkHalfClamped_val_zero, max_eq_left (c w.1).2.2]
          simp only [embScaled, hval, c.left_inv hw'.1.1])
        continuous_toFun :=
          (c.continuousOn_invFun.comp_continuous (hemb_cont.comp
            (continuous_const.add (continuous_const.mul continuous_subtype_val)))
            hembScaled_tgt).subtype_mk _
        continuous_invFun :=
          ((((continuous_halfCoord.comp continuous_snd).comp_continuousOn
              (c.continuousOn_toFun.mono fun w hw ↦ (hVcar_eq ▸ hw).1.1)).sub continuousOn_const).div_const δ
            |> continuousOn_iff_continuous_domRestrict.mp).subtype_mk _ }
    refine ⟨⟨Vcar, hVcar_open, hVcar_not_p₀, homeoV⟩, ?_⟩
    change q ∈ Vcar; rw [hVcar_eq]; exact ⟨hqO, by simp [r₀, hδpos]⟩
  choose V_of hq_mem using hexChart
  let ι := Option {q : B.W // q ≠ p₀}
  let Ucov : ι → Set B.W := fun
    | none => B.leftCollar.target
    | some q => (V_of q.1 q.2).carrier
  have hUcov_open : ∀ i : ι, IsOpen (Ucov i) := fun
    | none => B.leftCollar.isOpen_target
    | some q => (V_of q.1 q.2).isOpen_carrier
  have hUcov_univ : (univ : Set B.W) ⊆ ⋃ i : ι, Ucov i := fun w _ ↦ by
    by_cases h : w = p₀
    · exact mem_iUnion.mpr ⟨none, show w ∈ B.leftCollar.target by rw [h]; exact B.leftCollar.bdy_mem_target ()⟩
    · exact mem_iUnion.mpr ⟨some ⟨w, h⟩, hq_mem w h⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Ucov hUcov_open hUcov_univ
  classical
  let sInt : Finset {q : B.W // q ≠ p₀} := s.biUnion fun o ↦ o.toFinset
  let eqv := sInt.equivFin
  let Vfin : Fin sInt.card → OpenIntervalChart B.W p₀ := fun i ↦
    V_of (eqv.symm i).1.1 (eqv.symm i).1.2
  refine no_compact_t2_single_boundary γ₀ Vfin (eq_univ_of_forall fun w ↦ ?_)
  obtain ⟨i, his, hwi⟩ := mem_iUnion₂.mp (hs (mem_univ w))
  cases i with
  | none => exact Or.inl (hrange₀.symm ▸ hwi)
  | some q =>
    have hq_mem_sInt : q ∈ sInt := Finset.mem_biUnion.mpr ⟨some q, his, Option.mem_toFinset.mpr rfl⟩
    refine Or.inr (mem_iUnion.mpr ⟨eqv ⟨q, hq_mem_sInt⟩, ?_⟩)
    simpa [Vfin] using hwi

/-- The 0-dimensional smooth unoriented bordism group `𝔑_0(pt)` is nontrivial. -/
theorem nontrivial_unorientedBordismGroup_zero : Nontrivial (UnorientedBordismGroup 0 PUnit) :=
  ⟨UnorientedBordismGroupK.mk pointSingularManifold, 0, point_ne_zero⟩

end SymmetryPhysics.Topology.GeometricBordism
