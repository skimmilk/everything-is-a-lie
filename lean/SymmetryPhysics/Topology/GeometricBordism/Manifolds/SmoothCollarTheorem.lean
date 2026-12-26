/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.InwardPushIn

/-!
# Smooth Collar Neighborhood Theorem

Proves the Smooth Collar Neighborhood Theorem for compact Hausdorff `C^∞` manifolds with boundary:

1. `exists_boundaryCollar_of_compact`: every compact Hausdorff `C^∞` manifold with boundary `W`
   modelled on `(𝓡 d).prod (𝓡∂ 1)` admits a smooth `BoundaryCollar (𝓡 d) ∞ (∂W) W` whose boundary
   inclusion `c.bdy` is `Subtype.val`.
2. `BoundaryCollar.splitSumLeft`, `BoundaryCollar.splitSumRight`, and
   `exists_disjoint_boundaryCollars`: if `∂W ≃ₘ^∞ M₁ ⊕ M₂` (in particular, for any clopen
   decomposition of `∂W`), then `M₁` and `M₂` admit disjoint smooth boundary collars in `W` whose
   boundary images cover `∂W`.
3. Concrete non-vacuous witnesses on `Unit × [0, 1]` (`d = 0`) and `S¹ × [0, 1]` (`d = 1`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Local Diffeomorphism and Uniform Collar Thickness -/

section CollarConstruction

variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Local diffeomorphism data for a collar candidate `H : ∂W × [0, 1) → W` at a boundary point. -/
private structure LocalCollarInverse (H : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1 → W)
    (q₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W) where
  src : Set (((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1)
  tgt : Set W
  inv : W → ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1
  open_src : IsOpen src
  open_tgt : IsOpen tgt
  mem_src : (q₀, (0 : EuclideanHalfSpace 1)) ∈ src
  src_sub : src ⊆ collarDomain (((𝓡 d).prod (𝓡∂ 1)).boundary W)
  maps_src : ∀ p ∈ src, H p ∈ tgt ∧ inv (H p) = p
  maps_tgt : ∀ w ∈ tgt, inv w ∈ src ∧ H (inv w) = w
  smooth_inv : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ inv tgt

/-- Lift `halfSpace_localDiffeo` from chart coordinates to a `LocalCollarInverse` at `q₀ : ∂W`. -/
private lemma exists_localCollarInverse
    {H : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1 → W}
    (hH_smooth : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ H
      (collarDomain (((𝓡 d).prod (𝓡∂ 1)).boundary W)))
    (hH0 : ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, H (q, 0) = q.1)
    (q₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (hinward :
      let J := (𝓡 d).prod (𝓡∂ 1)
      let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
      let c := boundaryChartOf q₀ e (chart_mem_atlas _ q₀.1)
      let F : HalfProd d → HalfProd d :=
        fun p ↦ e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0)))
      0 < (fderivWithin ℝ F (halfPosSet d) (e.extend J q₀.1) (0, unitVec1)).2 0) :
    Nonempty (LocalCollarInverse H q₀) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
  have he_mem : e ∈ atlas _ W := chart_mem_atlas _ q₀.1
  let c := boundaryChartOf q₀ e he_mem
  have hc_mem : c ∈ atlas (EuclideanSpace ℝ (Fin d)) (J.boundary W) := ⟨q₀, e, he_mem, rfl⟩
  let F : HalfProd d → HalfProd d := fun p ↦ e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0)))
  have hq₀_snd : (e.extend J q₀.1).2 = 0 := by
    have h0 := (isBoundaryPoint_iff_chart_snd_eq_zero he_mem (mem_chart_source _ q₀.1)).mp q₀.2
    change (e q₀.1).2.1 = 0; rw [h0]; rfl
  let x₀ : EuclideanSpace ℝ (Fin d) := (e q₀.1).1
  have hx₀_eq : ((x₀, (0 : EuclideanSpace ℝ (Fin 1))) : HalfProd d) = e.extend J q₀.1 :=
    Prod.ext rfl hq₀_snd.symm
  -- Open domain `U ⊆ HalfProd d` where `p.1 ∈ c.target`, `p.2 0 < 1`, and `H(c.symm p.1, mkHalfClamped (p.2 0)) ∈ e.source`.
  let ψ_lift : HalfProd d → J.boundary W × EuclideanHalfSpace 1 :=
    fun p ↦ (c.symm p.1, mkHalfClamped (p.2 0))
  have hψ_cont : ContinuousOn ψ_lift (c.target ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < 1}) :=
    (c.continuousOn_invFun.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)).prodMk
      (continuous_mkHalfClamped.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).continuousOn
  have hH_cont : ContinuousOn H (collarDomain (J.boundary W)) := hH_smooth.continuousOn
  have hdom_open : IsOpen (c.target ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < 1}) :=
    c.open_target.prod (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hψ_maps : MapsTo ψ_lift (c.target ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < 1})
      (collarDomain (J.boundary W)) := fun p ⟨_, ht1⟩ ↦ by
    change max (p.2 0) 0 < 1; exact max_lt ht1 zero_lt_one
  let U : Set (HalfProd d) :=
    (c.target ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < 1}) ∩ (H ∘ ψ_lift) ⁻¹' e.source
  have hU_open : IsOpen U :=
    (hH_cont.comp hψ_cont hψ_maps).isOpen_inter_preimage hdom_open e.open_source
  have hx₀_U : ((x₀, 0) : HalfProd d) ∈ U := by
    refine ⟨⟨c.map_source (mem_chart_source _ q₀.1), by simp⟩, ?_⟩
    rw [mem_preimage, Function.comp_apply]
    have hq : c.symm x₀ = q₀ := c.left_inv (mem_chart_source _ q₀.1)
    have h0 : mkHalfClamped ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      rw [PiLp.zero_apply, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
    change H (c.symm x₀, mkHalfClamped ((0 : EuclideanSpace ℝ (Fin 1)) 0)) ∈ e.source
    rw [hq, h0, hH0]; exact mem_chart_source _ q₀.1
  -- Smoothness of `F` on `U ∩ halfPosSet d`.
  have hF_smooth : ContDiffOn ℝ ∞ F (U ∩ halfPosSet d) := by
    have hc_prod : c.prod (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1)) ∈
        IsManifold.maximalAtlas J ∞ (J.boundary W × EuclideanHalfSpace 1) :=
      IsManifold.subset_maximalAtlas
        (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
          (q₀, (0 : EuclideanHalfSpace 1)))
    have he_max : e ∈ IsManifold.maximalAtlas J ∞ W := IsManifold.subset_maximalAtlas he_mem
    let S : Set (J.boundary W × EuclideanHalfSpace 1) :=
      (c.source ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1}) ∩ H ⁻¹' e.source
    have hS_src : S ⊆ (c.prod (chartAt (EuclideanHalfSpace 1) 0)).source :=
      fun ⟨q, _⟩ ⟨⟨hq, _⟩, _⟩ ↦ ⟨hq, mem_univ _⟩
    have hS_tgt : MapsTo H S e.source := fun _ h ↦ h.2
    have hOn := (contMDiffOn_iff_of_mem_maximalAtlas' (f := H) (s := S) hc_prod he_max
      hS_src hS_tgt).mp (hH_smooth.mono fun ⟨_, t⟩ ⟨⟨_, ht⟩, _⟩ ↦ ht)
    have hsub : U ∩ halfPosSet d ⊆
        (c.prod (chartAt (EuclideanHalfSpace 1) 0)).extend J '' S := by
      intro p ⟨⟨⟨hp1, hp2⟩, hp_src⟩, hpH⟩
      refine ⟨ψ_lift p, ⟨⟨c.map_target hp1, ?_⟩, hp_src⟩, ?_⟩
      · change max (p.2 0) 0 < 1; exact max_lt hp2 zero_lt_one
      · apply Prod.ext
        · exact c.right_inv hp1
        · ext i; rw [Subsingleton.elim i 0]
          change max (p.2 0) 0 = p.2 0; exact max_eq_left ((mem_halfPosSet_iff p).mp hpH)
    refine (hOn.mono hsub).congr fun p ⟨_, hpH⟩ ↦ ?_
    change e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0))) =
      e.extend J (H (c.symm p.1, (𝓡∂ 1).symm p.2))
    rw [show mkHalfClamped (p.2 0) = (𝓡∂ 1).symm p.2 by ext i; rw [Subsingleton.elim i 0]; rfl]
  have hF_bdy : ∀ x, ((x, 0) : HalfProd d) ∈ U → F (x, 0) = (x, 0) := fun x hx ↦ by
    have h0 : mkHalfClamped ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      rw [PiLp.zero_apply, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
    change e.extend J (H (c.symm x, mkHalfClamped ((0 : EuclideanSpace ℝ (Fin 1)) 0))) = (x, 0)
    rw [h0, hH0, boundaryChartOf_symm_val q₀ e he_mem hx.1.1]
    change J (e (e.symm (x, 0))) = (x, 0); rw [e.right_inv hx.1.1]; rfl
  obtain ⟨r, hr_pos, G, hV_maps, hG_smooth, W₀, hW₀_open, hx₀_W₀, hW₀_sub, hW₀_maps⟩ :=
    halfSpace_localDiffeo hU_open hF_smooth hx₀_U (fun _ _ ↦ mem_range_self _) hF_bdy
      (hx₀_eq.symm ▸ hinward)
  -- Lift `G`, `V`, `W₀` back to `W` and `∂W × EuclideanHalfSpace 1`.
  let V : Set (HalfProd d) := Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < r}
  let V_open : Set (HalfProd d) := Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < r}
  have hV_open : IsOpen V_open :=
    Metric.isOpen_ball.prod (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  let tgt₀ : Set W := e.source ∩ (e.extend J) ⁻¹' V_open
  have htgt₀_open : IsOpen tgt₀ := by
    change IsOpen (e.source ∩ (e.extend J) ⁻¹' V_open)
    rw [← e.extend_source (I := J)]
    exact (e.continuousOn_extend (I := J)).isOpen_inter_preimage
      (e.extend_source (I := J) ▸ e.open_source) hV_open
  let inv₀ : W → J.boundary W × EuclideanHalfSpace 1 := fun w ↦ ψ_lift (G (e.extend J w))
  have htgt₀_memV : ∀ w ∈ tgt₀, e.extend J w ∈ V := fun w hw ↦
    ⟨hw.2.1, (mem_halfPosSet_iff _).mp (mem_range_self _), hw.2.2⟩
  let src₀ : Set (J.boundary W × EuclideanHalfSpace 1) :=
    (c.source ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1}) ∩
      (fun p : J.boundary W × EuclideanHalfSpace 1 ↦ ((c p.1, p.2.1) : HalfProd d)) ⁻¹' W₀
  have hsrc₀_open : IsOpen src₀ := by
    have hcont : ContinuousOn (fun p : J.boundary W × EuclideanHalfSpace 1 ↦ ((c p.1, p.2.1) : HalfProd d))
        (c.source ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1}) :=
      (c.continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn
    exact hcont.isOpen_inter_preimage
      (c.open_source.prod (isOpen_lt continuous_halfCoord continuous_const)) hW₀_open
  have hinv₀_smooth : ContMDiffOn J J ∞ inv₀ tgt₀ := by
    have hc_prod : c.prod (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1)) ∈
        IsManifold.maximalAtlas J ∞ (J.boundary W × EuclideanHalfSpace 1) :=
      IsManifold.subset_maximalAtlas
        (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
          (q₀, (0 : EuclideanHalfSpace 1)))
    have hmaps_src : MapsTo inv₀ tgt₀ (c.prod (chartAt (EuclideanHalfSpace 1) 0)).source := fun w hw ↦
      ⟨c.map_target (hV_maps _ (htgt₀_memV w hw)).1.1.1.1, mem_univ _⟩
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas he_mem) hc_prod
      (fun _ hw ↦ hw.1) hmaps_src]
    have hsub : e.extend J '' tgt₀ ⊆ V := by rintro _ ⟨w, hw, rfl⟩; exact htgt₀_memV w hw
    refine (hG_smooth.mono hsub).congr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hlinv := e.extend_left_inv (I := J) hw.1
    rw [Function.comp_apply, Function.comp_apply, hlinv]
    have hGmem := (hV_maps _ (htgt₀_memV w hw)).1
    apply Prod.ext
    · exact c.right_inv hGmem.1.1.1
    · ext i; rw [Subsingleton.elim i 0]
      change max ((G (e.extend J w)).2 0) 0 = (G (e.extend J w)).2 0
      exact max_eq_left ((mem_halfPosSet_iff _).mp hGmem.2)
  -- Shrink `tgt` and `src` symmetrically so `H` and `inv₀` form an exact bijection between open sets.
  let tgt : Set W := tgt₀ ∩ inv₀ ⁻¹' src₀
  have htgt_open : IsOpen tgt := hinv₀_smooth.continuousOn.isOpen_inter_preimage htgt₀_open hsrc₀_open
  let src : Set (J.boundary W × EuclideanHalfSpace 1) := src₀ ∩ H ⁻¹' tgt
  have hsrc_open : IsOpen src :=
    (hH_cont.mono fun _ hp ↦ hp.1.2).isOpen_inter_preimage hsrc₀_open htgt_open
  have hsrc₀_maps : ∀ p ∈ src₀, H p ∈ tgt₀ ∧ inv₀ (H p) = p := fun ⟨q, t⟩ ⟨⟨hq, _⟩, hpW₀⟩ ↦ by
    have hpH : ((c q, t.1) : HalfProd d) ∈ halfPosSet d := (mem_halfPosSet_iff _).mpr t.2
    have hlift : ψ_lift (c q, t.1) = (q, t) :=
      Prod.ext (c.left_inv hq) (mkHalfClamped_of_nonneg t)
    have hHmem : H (q, t) ∈ e.source := by
      have hU := hW₀_sub hpW₀; simpa [hlift] using hU.2
    have hF_eq : F (c q, t.1) = e.extend J (H (q, t)) := by
      change e.extend J (H (ψ_lift (c q, t.1))) = _; rw [hlift]
    have hW := hW₀_maps (c q, t.1) ⟨hpW₀, hpH⟩
    refine ⟨⟨hHmem, ?_⟩, ?_⟩
    · rw [mem_preimage, ← hF_eq]; exact ⟨hW.1.1, hW.1.2.2⟩
    · simp only [inv₀, ← hF_eq, hW.2, hlift]
  have htgt₀_Hinv : ∀ w ∈ tgt₀, H (inv₀ w) = w := fun w hw ↦ by
    have hG := hV_maps (e.extend J w) (htgt₀_memV w hw)
    have hHsrc : H (inv₀ w) ∈ e.source := hG.1.1.2
    have heq : e.extend J (H (inv₀ w)) = e.extend J w := hG.2
    have := congrArg (e.extend J).symm heq
    rwa [(e.extend J).left_inv (e.extend_source (I := J) ▸ hHsrc),
      (e.extend J).left_inv (e.extend_source (I := J) ▸ hw.1)] at this
  have hq₀_src₀ : (q₀, (0 : EuclideanHalfSpace 1)) ∈ src₀ :=
    ⟨⟨mem_chart_source _ q₀.1, by change (0 : ℝ) < 1; norm_num⟩, hx₀_W₀⟩
  have hq₀_src : (q₀, (0 : EuclideanHalfSpace 1)) ∈ src := by
    refine ⟨hq₀_src₀, ?_⟩
    have h1 := hsrc₀_maps _ hq₀_src₀
    exact ⟨h1.1, by rw [mem_preimage, h1.2]; exact hq₀_src₀⟩
  exact ⟨⟨src, tgt, inv₀, hsrc_open, htgt_open, hq₀_src, fun _ hp ↦ hp.1.1.2,
    fun p hp ↦ ⟨hp.2, (hsrc₀_maps p hp.1).2⟩,
    fun w hw ↦ ⟨⟨hw.2, by rw [mem_preimage, htgt₀_Hinv w hw.1]; exact hw⟩, htgt₀_Hinv w hw.1⟩,
    hinv₀_smooth.mono inter_subset_left⟩⟩

/-- Compactness argument yielding a uniform collar thickness `ε ∈ (0, 1]` on which `H` is globally
injective and covered by local collar inverses. -/
private lemma exists_uniform_collar_thickness [T2Space W] [CompactSpace W]
    {H : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1 → W}
    (hH_smooth : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ H
      (collarDomain (((𝓡 d).prod (𝓡∂ 1)).boundary W)))
    (hH0 : ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, H (q, 0) = q.1)
    (hloc : ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, Nonempty (LocalCollarInverse H q)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      InjOn H {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1 | p.2.1 0 < ε} ∧
      ∀ p : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1, p.2.1 0 < ε →
        ∃ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, ∃ L : LocalCollarInverse H q, p ∈ L.src := by
  let B := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let L : ∀ q : B, LocalCollarInverse H q := fun q ↦ Classical.choice (hloc q)
  have hprod_nbhd : ∀ q : B, ∃ (U : Set B) (δ : ℝ), IsOpen U ∧ q ∈ U ∧ 0 < δ ∧
      ∀ p : B × EuclideanHalfSpace 1, p.1 ∈ U → p.2.1 0 < δ → p ∈ (L q).src := fun q ↦ by
    obtain ⟨U, V, hU, hV, hqU, h0V, hUV⟩ := isOpen_prod_iff.mp (L q).open_src q 0 (L q).mem_src
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hV.preimage continuous_mkHalfClamped) 0
      (by rw [mem_preimage, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact h0V)
    refine ⟨U, δ, hU, hqU, hδ, fun p hpU hpδ ↦ hUV ⟨hpU, ?_⟩⟩
    have hcl : mkHalfClamped (p.2.1 0) ∈ V := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg p.2.2]; exact hpδ)
    rwa [mkHalfClamped_of_nonneg p.2] at hcl
  choose U δ hU_open hqU hδ_pos hUδ_sub using hprod_nbhd
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun q _ ↦
    mem_iUnion.mpr ⟨q, hqU q⟩
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨1, zero_lt_one, le_rfl, ?_, ?_⟩
    · intro p _; exact ((by simpa using hs_cov (mem_univ p.1) : p.1 ∈ (∅ : Set B))).elim
    · intro p _; exact ((by simpa using hs_cov (mem_univ p.1) : p.1 ∈ (∅ : Set B))).elim
  · let ε₁ : ℝ := min 1 (s.inf' hs_ne δ)
    have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one ((Finset.lt_inf'_iff hs_ne).mpr fun q _ ↦ hδ_pos q)
    have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
    have hcov₁ : ∀ p : B × EuclideanHalfSpace 1, p.2.1 0 < ε₁ → ∃ q : B, p ∈ (L q).src :=
      fun p hp ↦ by
        obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs_cov (mem_univ p.1))
        exact ⟨q, hUδ_sub q p hpq (lt_of_lt_of_le hp ((min_le_right _ _).trans (Finset.inf'_le δ hqs)))⟩
    suffices h_inj : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ InjOn H {p : B × EuclideanHalfSpace 1 | p.2.1 0 < ε} by
      obtain ⟨ε, hε_pos, hε_le, hinj⟩ := h_inj
      refine ⟨ε, hε_pos, hε_le.trans hε₁_le1, hinj, fun p hp ↦ ?_⟩
      obtain ⟨q, hpq⟩ := hcov₁ p (lt_of_lt_of_le hp hε_le)
      exact ⟨q, L q, hpq⟩
    by_contra h_no
    push Not at h_no
    have h_pair : ∀ k : ℕ, ∃ p q : B × EuclideanHalfSpace 1,
        p.2.1 0 < min ε₁ (1 / ((k : ℝ) + 1)) ∧ q.2.1 0 < min ε₁ (1 / ((k : ℝ) + 1)) ∧
        H p = H q ∧ p ≠ q := fun k ↦ by
      have hr_pos : 0 < min ε₁ (1 / ((k : ℝ) + 1)) := lt_min hε₁_pos (by positivity)
      have hnot := h_no (min ε₁ (1 / ((k : ℝ) + 1))) hr_pos (min_le_left _ _)
      unfold Set.InjOn at hnot; push Not at hnot
      obtain ⟨p, hp, q, hq, heq, hne⟩ := hnot
      exact ⟨p, q, hp, hq, heq, hne⟩
    choose p q hp_lt hq_lt hpq_eq hpq_ne using h_pair
    let F : Filter (B × B) := Filter.map (fun k : ℕ ↦ ((p k).1, (q k).1)) atTop
    have hF_neBot : F.NeBot := Filter.map_neBot
    obtain ⟨⟨x, y⟩, _, hcl⟩ := isCompact_univ.exists_clusterPt (f := F) (by simp)
    have hfreq : ∀ {N : Set (B × B)}, N ∈ 𝓝 (x, y) → ∀ K : ℕ,
        ∃ k : ℕ, K ≤ k ∧ ((p k).1, (q k).1) ∈ N := fun {N} hN K ↦ by
      have h1 : ∃ᶠ z in F, z ∈ N := hcl.frequently hN
      have h2 : ∃ᶠ k : ℕ in atTop, ((p k).1, (q k).1) ∈ N := by
        simpa [F, Filter.frequently_map] using h1
      exact (Filter.frequently_atTop.mp h2) K
    have hxy : x = y := by
      by_contra hne
      obtain ⟨Nx, Ny, hNx_open, hNy_open, hxNx, hyNy, hdisj⟩ := t2_separation (fun h ↦ hne (Subtype.ext h))
      have hpx_open : IsOpen (collarDomain B ∩ H ⁻¹' Nx) :=
        hH_smooth.continuousOn.isOpen_inter_preimage (isOpen_collarDomain B) hNx_open
      have hpy_open : IsOpen (collarDomain B ∩ H ⁻¹' Ny) :=
        hH_smooth.continuousOn.isOpen_inter_preimage (isOpen_collarDomain B) hNy_open
      obtain ⟨Ux, Vx, hUx, hVx, hxUx, h0Vx, hUVx⟩ :=
        isOpen_prod_iff.mp hpx_open x 0 ⟨mem_collarDomain_zero x, by rwa [mem_preimage, hH0]⟩
      obtain ⟨Uy, Vy, hUy, hVy, hyUy, h0Vy, hUVy⟩ :=
        isOpen_prod_iff.mp hpy_open y 0 ⟨mem_collarDomain_zero y, by rwa [mem_preimage, hH0]⟩
      obtain ⟨δx, hδx, hδx_sub⟩ := Metric.isOpen_iff.mp (hVx.preimage continuous_mkHalfClamped) 0
        (by rw [mem_preimage, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact h0Vx)
      obtain ⟨δy, hδy, hδy_sub⟩ := Metric.isOpen_iff.mp (hVy.preimage continuous_mkHalfClamped) 0
        (by rw [mem_preimage, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact h0Vy)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hδx hδy)
      obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds (hUx.mem_nhds hxUx) (hUy.mem_nhds hyUy)) K
      have h1k : 1 / ((k : ℝ) + 1) < min δx δy :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkK)) hK
      have hpk_Vx : (p k).2 ∈ Vx := by
        have hcl' : mkHalfClamped ((p k).2.1 0) ∈ Vx := hδx_sub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (p k).2.2]
          exact (lt_of_lt_of_le (hp_lt k) (min_le_right _ _)).trans (h1k.trans_le (min_le_left _ _)))
        rwa [mkHalfClamped_of_nonneg (p k).2] at hcl'
      have hqk_Vy : (q k).2 ∈ Vy := by
        have hcl' : mkHalfClamped ((q k).2.1 0) ∈ Vy := hδy_sub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (q k).2.2]
          exact (lt_of_lt_of_le (hq_lt k) (min_le_right _ _)).trans (h1k.trans_le (min_le_right _ _)))
        rwa [mkHalfClamped_of_nonneg (q k).2] at hcl'
      exact Set.disjoint_left.mp hdisj (hUVx ⟨hkx, hpk_Vx⟩).2 (hpq_eq k ▸ (hUVy ⟨hky, hqk_Vy⟩).2)
    subst hxy
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (hδ_pos x)
    obtain ⟨k, hkK, hkx, hky⟩ := hfreq (prod_mem_nhds ((hU_open x).mem_nhds (hqU x)) ((hU_open x).mem_nhds (hqU x))) K
    have h1k : 1 / ((k : ℝ) + 1) < δ x :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkK)) hK
    have hp_src : p k ∈ (L x).src := hUδ_sub x (p k) hkx ((lt_of_lt_of_le (hp_lt k) (min_le_right _ _)).trans h1k)
    have hq_src : q k ∈ (L x).src := hUδ_sub x (q k) hky ((lt_of_lt_of_le (hq_lt k) (min_le_right _ _)).trans h1k)
    have heq := congrArg (L x).inv (hpq_eq k)
    rw [((L x).maps_src _ hp_src).2, ((L x).maps_src _ hq_src).2] at heq; exact hpq_ne k heq

/-! ### 2. Main Smooth Collar Neighborhood Theorem -/

private lemma contMDiff_scaleHalf (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : EuclideanHalfSpace 1 ↦ mkHalf (c * t.1 0) (mul_nonneg hc t.2)) := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨Continuous.continuousAt (Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.mul continuous_halfCoord)) _), ?_⟩
  refine ((contDiff_id.const_smul c : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) ↦ c • v).contDiffWithinAt).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rcases hv with ⟨q, rfl⟩
    ext i; rw [Subsingleton.elim i 0]
    change c * ((𝓡∂ 1).symm ((𝓡∂ 1) q)).1 0 = c * q.1 0
    rw [(𝓡∂ 1).left_inv q]
  · ext i; rw [Subsingleton.elim i 0]
    change c * ((𝓡∂ 1).symm ((𝓡∂ 1) t)).1 0 = c * t.1 0
    rw [(𝓡∂ 1).left_inv t]

/-- **Smooth Collar Neighborhood Theorem:** Every compact Hausdorff `C^∞` manifold with boundary `W`
modelled on `(𝓡 d).prod (𝓡∂ 1)` admits a smooth `BoundaryCollar (𝓡 d) ∞ (∂W) W` whose boundary
inclusion `c.bdy` equals `Subtype.val : ∂W → W`. -/
theorem exists_boundaryCollar_of_compact [T2Space W] [CompactSpace W] :
    ∃ c : BoundaryCollar (𝓡 d) ∞ (((𝓡 d).prod (𝓡∂ 1)).boundary W) W,
      ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, c.bdy q = q.1 := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let B := J.boundary W
  obtain ⟨H, hH_smooth, hH0, hinward⟩ := exists_inward_collar_map (d := d) (W := W)
  have hloc : ∀ q : B, Nonempty (LocalCollarInverse H q) :=
    fun q ↦ exists_localCollarInverse hH_smooth hH0 q (hinward q)
  obtain ⟨ε, hε_pos, hε_le1, hinj, hcov⟩ := exists_uniform_collar_thickness hH_smooth hH0 hloc
  let S_ε : Set (B × EuclideanHalfSpace 1) := {p | p.2.1 0 < ε}
  let scale : B × EuclideanHalfSpace 1 → B × EuclideanHalfSpace 1 :=
    fun p ↦ (p.1, mkHalf (ε * p.2.1 0) (mul_nonneg hε_pos.le p.2.2))
  let unscale : B × EuclideanHalfSpace 1 → B × EuclideanHalfSpace 1 :=
    fun p ↦ (p.1, mkHalf (ε⁻¹ * p.2.1 0) (mul_nonneg (inv_nonneg.mpr hε_pos.le) p.2.2))
  have hscale_smooth : ContMDiff J J ∞ scale :=
    contMDiff_fst.prodMk ((contMDiff_scaleHalf ε hε_pos.le).comp contMDiff_snd)
  have hunscale_smooth : ContMDiff J J ∞ unscale :=
    contMDiff_fst.prodMk ((contMDiff_scaleHalf ε⁻¹ (inv_nonneg.mpr hε_pos.le)).comp contMDiff_snd)
  have hscale_mem : ∀ p : collarOpen B, scale p.1 ∈ S_ε := fun p ↦ by
    have hp2 : p.1.2.1 0 < 1 := p.2; change ε * p.1.2.1 0 < ε; nlinarith [hp2, hε_pos]
  have hunscale_mem : ∀ p ∈ S_ε, unscale p ∈ collarDomain B := fun p hp ↦ by
    change ε⁻¹ * p.2.1 0 < 1; rw [inv_mul_lt_iff₀ hε_pos, mul_one]; exact hp
  have hunscale_scale : ∀ p : B × EuclideanHalfSpace 1, unscale (scale p) = p := fun ⟨_, t⟩ ↦
    Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; change ε⁻¹ * (ε * t.1 0) = t.1 0
                     rw [← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul])
  have hscale_unscale : ∀ p : B × EuclideanHalfSpace 1, scale (unscale p) = p := fun ⟨_, t⟩ ↦
    Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; change ε * (ε⁻¹ * t.1 0) = t.1 0
                     rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul])
  let f : collarOpen B → W := fun p ↦ H (scale p.1)
  have hf_inj : Injective f := fun p₁ p₂ h ↦ Subtype.ext (by
    rw [← hunscale_scale p₁.1, hinj (hscale_mem p₁) (hscale_mem p₂) h, hunscale_scale p₂.1])
  have hS_open : IsOpen S_ε := isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const
  have hrange_open : IsOpen (Set.range f) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨p, rfl⟩
    obtain ⟨_, L, hpL⟩ := hcov (scale p.1) (hscale_mem p)
    let N : Set W := L.tgt ∩ L.inv ⁻¹' S_ε
    have hN_open : IsOpen N := L.smooth_inv.continuousOn.isOpen_inter_preimage L.open_tgt hS_open
    have hfp_N : f p ∈ N := ⟨(L.maps_src _ hpL).1, by rw [mem_preimage, (L.maps_src _ hpL).2]; exact hscale_mem p⟩
    refine mem_of_superset (hN_open.mem_nhds hfp_N) fun w ⟨hw_tgt, hw_S⟩ ↦
      ⟨⟨unscale (L.inv w), hunscale_mem _ hw_S⟩, by
        change H (scale (unscale (L.inv w))) = w; rw [hscale_unscale, (L.maps_tgt w hw_tgt).2]⟩
  let tgtOpen : Opens W := ⟨Set.range f, hrange_open⟩
  let eEquiv : collarOpen B ≃ tgtOpen :=
    Equiv.ofBijective (fun p ↦ ⟨f p, ⟨p, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  have h_to : ContMDiff J J ∞ eEquiv := by
    rw [BoundaryCollar.contMDiff_opens_iff]; intro p
    have hsub_col : scale p.1 ∈ collarDomain B := lt_of_lt_of_le (hscale_mem p) hε_le1
    have hH_at : ContMDiffAt J J ∞ H (scale p.1) :=
      (hH_smooth (scale p.1) hsub_col).contMDiffAt ((isOpen_collarDomain B).mem_nhds hsub_col)
    change ContMDiffAt J J ∞ (H ∘ (scale ∘ Subtype.val)) p
    exact hH_at.comp p ((hscale_smooth.comp contMDiff_subtype_val) p)
  have h_inv : ContMDiff J J ∞ eEquiv.symm := by
    rw [BoundaryCollar.contMDiff_opens_iff]
    intro w
    let p := eEquiv.symm w
    have hfp : f p = w.1 := congrArg Subtype.val (eEquiv.apply_symm_apply w)
    obtain ⟨q, L, hpL⟩ := hcov (scale p.1) (hscale_mem p)
    let N : Set W := L.tgt ∩ L.inv ⁻¹' S_ε
    have hN_open : IsOpen N := L.smooth_inv.continuousOn.isOpen_inter_preimage L.open_tgt hS_open
    have hw_N : w.1 ∈ N := hfp ▸ ⟨(L.maps_src _ hpL).1, by rw [mem_preimage, (L.maps_src _ hpL).2]; exact hscale_mem p⟩
    have hloc_smooth : ContMDiffAt J J ∞ (fun z : tgtOpen ↦ unscale (L.inv z.1)) w :=
      (hunscale_smooth (L.inv w.1)).comp w
        (((L.smooth_inv w.1 hw_N.1).contMDiffAt (L.open_tgt.mem_nhds hw_N.1)).comp w
          (contMDiff_subtype_val w))
    refine hloc_smooth.congr_of_eventuallyEq ?_
    filter_upwards [(hN_open.preimage continuous_subtype_val).mem_nhds hw_N] with z hz
    have hHz : H (scale (eEquiv.symm z).1) = z.1 := congrArg Subtype.val (eEquiv.apply_symm_apply z)
    have hL_eq : H (L.inv z.1) = z.1 := (L.maps_tgt z.1 hz.1).2
    have hscale_eq : scale (eEquiv.symm z).1 = L.inv z.1 :=
      hinj (hscale_mem (eEquiv.symm z)) hz.2 (hHz.trans hL_eq.symm)
    change (eEquiv.symm z).1 = unscale (L.inv z.1)
    rw [← hscale_eq, hunscale_scale]
  refine ⟨⟨tgtOpen, ⟨eEquiv, h_to, h_inv⟩⟩, fun q ↦ ?_⟩
  change H (q, mkHalf (ε * (0 : ℝ)) _) = q.1
  have h0 : mkHalf (ε * (0 : ℝ)) (mul_nonneg hε_pos.le le_rfl) = 0 := by
    ext i; rw [Subsingleton.elim i 0]; change ε * 0 = 0; ring
  rw [h0, hH0]

end CollarConstruction

/-! ### 3. Two-Component Disjoint Boundary Collars -/

section DisjointCollars

variable {E H M₁ M₂ W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {k : WithTop ℕ∞}
  [TopologicalSpace M₁] [ChartedSpace H M₁] [TopologicalSpace M₂] [ChartedSpace H M₂]
  [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]

/-- Left half of a collar on a disjoint union `M₁ ⊕ M₂`. -/
def BoundaryCollar.splitSumLeft (c : BoundaryCollar I k (M₁ ⊕ M₂) W) : BoundaryCollar I k M₁ W :=
  let U_inl : Opens (collarOpen (M₁ ⊕ M₂)) :=
    ⟨{p | p.1.1 ∈ Set.range (@Sum.inl M₁ M₂)},
      (isOpen_range_inl.preimage continuous_fst).preimage continuous_subtype_val⟩
  let tgt₁ : Opens W :=
    ⟨Subtype.val '' (c.toDiffeomorph '' (U_inl : Set (collarOpen (M₁ ⊕ M₂)))),
      c.isOpen_target.isOpenMap_subtype_val _ (c.toDiffeomorph.toHomeomorph.isOpenMap _ U_inl.isOpen)⟩
  have hle : tgt₁ ≤ c.targetOpen := fun _ ⟨v, _, hEq⟩ ↦ hEq ▸ v.2
  have hinl : ∀ w : tgt₁, (c.symmVal ⟨w.1, hle w.2⟩).1 ∈ Set.range (@Sum.inl M₁ M₂) := fun w ↦ by
    rcases w.2 with ⟨v, ⟨u, hu, rfl⟩, hEq⟩
    have hv : (⟨w.1, hle w.2⟩ : c.targetOpen) = c.toDiffeomorph u := Subtype.ext hEq.symm
    have hu' : u.1.1 ∈ Set.range (@Sum.inl M₁ M₂) := hu
    simpa [BoundaryCollar.symmVal, hv] using hu'
  { targetOpen := tgt₁
    toDiffeomorph :=
      { toEquiv :=
          { toFun := fun p ↦ ⟨c.val ⟨(.inl p.1.1, p.1.2), p.2⟩,
              ⟨c.toDiffeomorph ⟨(.inl p.1.1, p.1.2), p.2⟩, ⟨⟨(.inl p.1.1, p.1.2), p.2⟩, ⟨p.1.1, rfl⟩, rfl⟩, rfl⟩⟩
            invFun := fun w ↦
              ⟨((hinl w).choose, (c.symmVal ⟨w.1, hle w.2⟩).2), c.symmVal_mem_collar ⟨w.1, hle w.2⟩⟩
            left_inv := fun p ↦ by
              ext1; refine Prod.ext ?_ (by simp [c.symmVal_val])
              apply @Sum.inl_injective M₁ M₂
              let w : tgt₁ := ⟨c.val ⟨(.inl p.1.1, p.1.2), p.2⟩,
                ⟨c.toDiffeomorph ⟨(.inl p.1.1, p.1.2), p.2⟩,
                  ⟨⟨(.inl p.1.1, p.1.2), p.2⟩, ⟨p.1.1, rfl⟩, rfl⟩, rfl⟩⟩
              have hspec : Sum.inl (hinl w).choose = (c.symmVal ⟨w.1, hle w.2⟩).1 := (hinl w).choose_spec
              exact hspec.trans (by simp [w, c.symmVal_val])
            right_inv := fun w ↦ by
              ext1
              have hpair : (⟨(.inl (hinl w).choose, (c.symmVal ⟨w.1, hle w.2⟩).2),
                  c.symmVal_mem_collar ⟨w.1, hle w.2⟩⟩ : collarOpen (M₁ ⊕ M₂)) =
                  c.toDiffeomorph.symm ⟨w.1, hle w.2⟩ := by ext1; exact Prod.ext (hinl w).choose_spec rfl
              change (c.toDiffeomorph _).1 = w.1; rw [hpair, Diffeomorph.apply_symm_apply] }
        contMDiff_toFun := by
          rw [BoundaryCollar.contMDiff_opens_iff]
          have hι : ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
              (fun p : collarOpen M₁ ↦ (⟨(.inl p.1.1, p.1.2), p.2⟩ : collarOpen (M₁ ⊕ M₂))) := by
            rw [BoundaryCollar.contMDiff_opens_iff]
            exact ((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
          have hcomp := contMDiff_subtype_val.comp (c.toDiffeomorph.contMDiff.comp hι)
          exact hcomp
        contMDiff_invFun := by
          rw [BoundaryCollar.contMDiff_opens_iff]; intro w
          let x₀ : M₁ := (hinl w).choose
          have hsymm : ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k (fun z : tgt₁ ↦ c.symmVal ⟨z.1, hle z.2⟩) :=
            contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp (contMDiff_inclusion hle))
          have hAt := (((contMDiff_id.sumElim (contMDiff_const (c := x₀))).comp contMDiff_fst).prodMk
            contMDiff_snd).contMDiffAt.comp w (hsymm w)
          refine hAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
          exact Prod.ext (congrArg (Sum.elim id (fun _ : M₂ ↦ x₀)) (hinl z).choose_spec) rfl } }

@[simp] lemma BoundaryCollar.splitSumLeft_bdy (c : BoundaryCollar I k (M₁ ⊕ M₂) W) (x : M₁) :
    c.splitSumLeft.bdy x = c.bdy (.inl x) := rfl

/-- Right half of a collar on a disjoint union `M₁ ⊕ M₂`, defined via `Diffeomorph.sumComm`. -/
def BoundaryCollar.splitSumRight (c : BoundaryCollar I k (M₁ ⊕ M₂) W) : BoundaryCollar I k M₂ W :=
  (c.preComp (Diffeomorph.sumComm (I := I) (M := M₂) (M' := M₁) (n := k))).splitSumLeft

@[simp] lemma BoundaryCollar.splitSumRight_bdy (c : BoundaryCollar I k (M₁ ⊕ M₂) W) (y : M₂) :
    c.splitSumRight.bdy y = c.bdy (.inr y) := rfl

lemma BoundaryCollar.disjoint_splitSum (c : BoundaryCollar I k (M₁ ⊕ M₂) W) :
    Disjoint c.splitSumLeft.target c.splitSumRight.target := by
  rw [Set.disjoint_left]
  rintro w ⟨v₁, ⟨u₁, ⟨x, hx⟩, rfl⟩, hEq₁⟩ ⟨v₂, ⟨u₂, ⟨y, hy⟩, rfl⟩, hEq₂⟩
  have h1 : c.toDiffeomorph u₁ = c.toDiffeomorph ⟨(Sum.swap u₂.1.1, u₂.1.2), u₂.2⟩ :=
    Subtype.ext (hEq₁.trans hEq₂.symm)
  have h2 := congrArg (fun p : collarOpen (M₁ ⊕ M₂) ↦ p.1.1) (c.toDiffeomorph.injective h1)
  have h2' : Sum.inl x = Sum.inr y := by change u₁.1.1 = Sum.swap u₂.1.1 at h2; rw [← hx, ← hy] at h2; simp at h2
  exact Sum.inl_ne_inr h2'

/-- **Two-Component Smooth Collar Theorem:** If a compact Hausdorff `C^∞` manifold with boundary
`W` modelled on `(𝓡 d).prod (𝓡∂ 1)` has boundary diffeomorphic to `M₁ ⊕ M₂`, then `M₁` and `M₂`
admit disjoint smooth boundary collars in `W` covering `∂W`. -/
theorem exists_disjoint_boundaryCollars {d : ℕ} {M₁ M₂ W : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (φ : Diffeomorph (𝓡 d) (𝓡 d) (M₁ ⊕ M₂) (((𝓡 d).prod (𝓡∂ 1)).boundary W) ∞) :
    ∃ (c₁ : BoundaryCollar (𝓡 d) ∞ M₁ W) (c₂ : BoundaryCollar (𝓡 d) ∞ M₂ W),
      Disjoint c₁.target c₂.target ∧
      (∀ x : M₁, c₁.bdy x = (φ (.inl x)).1) ∧
      (∀ y : M₂, c₂.bdy y = (φ (.inr y)).1) ∧
      ((𝓡 d).prod (𝓡∂ 1)).boundary W = Set.range c₁.bdy ∪ Set.range c₂.bdy := by
  obtain ⟨c, hc_bdy⟩ := exists_boundaryCollar_of_compact (d := d) (W := W)
  let c' := c.preComp φ
  have h1 : ∀ x : M₁, c'.splitSumLeft.bdy x = (φ (.inl x)).1 := fun x ↦ hc_bdy (φ (.inl x))
  have h2 : ∀ y : M₂, c'.splitSumRight.bdy y = (φ (.inr y)).1 := fun y ↦ hc_bdy (φ (.inr y))
  refine ⟨c'.splitSumLeft, c'.splitSumRight, c'.disjoint_splitSum, h1, h2, ?_⟩
  ext w; constructor
  · intro hw
    rcases hφ : φ.symm ⟨w, hw⟩ with x | y
    · refine Or.inl ⟨x, ?_⟩
      rw [h1 x]
      exact congrArg Subtype.val (by simpa [hφ] using φ.apply_symm_apply ⟨w, hw⟩)
    · refine Or.inr ⟨y, ?_⟩
      rw [h2 y]
      exact congrArg Subtype.val (by simpa [hφ] using φ.apply_symm_apply ⟨w, hw⟩)
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · rw [h1 x]; exact (φ (.inl x)).2
    · rw [h2 y]; exact (φ (.inr y)).2

end DisjointCollars

/-! ### 4. Concrete Non-Vacuous Witnesses (`d = 0` and `d = 1`) -/

section Witnesses

@[instance_reducible]
private def unitChartedZero : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit where
  atlas := {(Homeomorph.homeomorphOfUnique Unit (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph}
  chartAt _ := (Homeomorph.homeomorphOfUnique Unit (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_singleton _

/-- Concrete `d = 0` witness: `Unit × [0, 1]` admits a smooth boundary collar. -/
theorem witness_collar_interval :
    letI := unitChartedZero
    letI : IsManifold (𝓡 0) ∞ Unit := by
      apply isManifold_of_contDiffOn; intro e e' he he'
      rw [mem_singleton_iff.mp he, mem_singleton_iff.mp he']
      exact contDiffOn_id.congr fun v _ ↦ by ext i; exact i.elim0
    ∃ c : BoundaryCollar (𝓡 0) ∞ (((𝓡 0).prod (𝓡∂ 1)).boundary (Unit × Icc (0 : ℝ) 1))
        (Unit × Icc (0 : ℝ) 1), ∀ q, c.bdy q = q.1 := by
  let _ := unitChartedZero
  have _ : IsManifold (𝓡 0) ∞ Unit := by
    apply isManifold_of_contDiffOn; intro e e' he he'
    rw [mem_singleton_iff.mp he, mem_singleton_iff.mp he']
    exact contDiffOn_id.congr fun v _ ↦ by ext i; exact i.elim0
  exact exists_boundaryCollar_of_compact

/-- Concrete `d = 1` witness: the compact cylinder `S¹ × [0, 1]` admits a smooth boundary collar. -/
theorem witness_collar_cylinder_S1 :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    ∃ c : BoundaryCollar (𝓡 1) ∞
        (((𝓡 1).prod (𝓡∂ 1)).boundary
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1),
      ∀ q, c.bdy q = q.1 := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exact exists_boundaryCollar_of_compact

end Witnesses

end SymmetryPhysics.Topology.GeometricBordism
