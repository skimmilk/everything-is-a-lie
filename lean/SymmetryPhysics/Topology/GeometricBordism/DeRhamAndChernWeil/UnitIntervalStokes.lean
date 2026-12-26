/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ManifoldStokes

/-!
# Dimension-Zero Stokes' Theorem on `[0, 1]`

Equips the closed unit interval `UnitInterval := Set.Icc (0 : ℝ) 1` with a compact oriented
smooth 1-manifold-with-boundary structure modelled on `(𝓡 0).prod (𝓡∂ 1)` and proves that
`manifold_stokes_bundled` recovers the Fundamental Theorem of Calculus
`∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0` for every `C^∞` function `g : ℝ → ℝ`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff MeasureTheory
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Smooth Oriented 1-Manifold-with-Boundary Structure on `[0, 1]` -/

/-- The closed unit interval `[0, 1]` as a compact Hausdorff manifold with boundary. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

instance : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc

private abbrev UnitIntervalModel : Type :=
  ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)

/-- Left chart on `[0, 1]` mapping `[0, 1)` to `{0} × [0, 1)`. -/
def unitLeftChart : OpenPartialHomeomorph UnitInterval UnitIntervalModel where
  toFun t := (0, mkHalfClamped t.1)
  invFun p := ⟨min (p.2.1 0) 1, ⟨le_min p.2.2 zero_le_one, min_le_right _ _⟩⟩
  source := {t : UnitInterval | t.1 < 1}
  target := {p : UnitIntervalModel | p.2.1 0 < 1}
  map_source' t ht := by change max t.1 0 < 1; rw [max_eq_left t.2.1]; exact ht
  map_target' p hp := by change min (p.2.1 0) 1 < 1; rw [min_eq_left (le_of_lt hp)]; exact hp
  left_inv' t _ := by
    ext1; change min (max t.1 0) 1 = t.1; rw [max_eq_left t.2.1, min_eq_left t.2.2]
  right_inv' p hp := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    ext i; rw [Subsingleton.elim i 0]
    change max (min (p.2.1 0) 1) 0 = p.2.1 0; rw [min_eq_left (le_of_lt hp), max_eq_left p.2.2]
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const
  continuousOn_toFun :=
    (continuous_const.prodMk (continuous_mkHalfClamped.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun :=
    (Continuous.subtype_mk
      ((continuous_halfCoord.comp continuous_snd).min continuous_const) _).continuousOn

/-- Right chart on `[0, 1]` mapping `(0, 1]` to `{0} × [0, 1)` via `t ↦ 1 - t`. -/
def unitRightChart : OpenPartialHomeomorph UnitInterval UnitIntervalModel where
  toFun t := (0, mkHalfClamped (1 - t.1))
  invFun p := ⟨max (1 - p.2.1 0) 0, ⟨le_max_right _ _, max_le (by linarith [p.2.2]) zero_le_one⟩⟩
  source := {t : UnitInterval | 0 < t.1}
  target := {p : UnitIntervalModel | p.2.1 0 < 1}
  map_source' t ht := by
    have h0 : 0 < t.1 := ht
    change max (1 - t.1) 0 < 1; rw [max_eq_left (by linarith [t.2.2])]; linarith
  map_target' p hp := by
    have h1 : p.2.1 0 < 1 := hp
    change 0 < max (1 - p.2.1 0) 0; rw [max_eq_left (by linarith)]; linarith
  left_inv' t _ := by
    ext1; change max (1 - max (1 - t.1) 0) 0 = t.1
    have h1 : max (1 - t.1) 0 = 1 - t.1 := max_eq_left (by linarith [t.2.2])
    rw [h1, sub_sub_cancel, max_eq_left t.2.1]
  right_inv' p hp := by
    have hlt : p.2.1 0 < 1 := hp
    refine Prod.ext (Subsingleton.elim _ _) ?_
    ext i; rw [Subsingleton.elim i 0]
    change max (1 - max (1 - p.2.1 0) 0) 0 = p.2.1 0
    have h1 : max (1 - p.2.1 0) 0 = 1 - p.2.1 0 := max_eq_left (by linarith)
    rw [h1, sub_sub_cancel, max_eq_left p.2.2]
  open_source := isOpen_lt continuous_const continuous_subtype_val
  open_target := isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const
  continuousOn_toFun :=
    (continuous_const.prodMk
      (continuous_mkHalfClamped.comp (continuous_const.sub continuous_subtype_val))).continuousOn
  continuousOn_invFun :=
    (Continuous.subtype_mk
      ((continuous_const.sub (continuous_halfCoord.comp continuous_snd)).max continuous_const) _).continuousOn

/-- Charted space structure on `[0, 1]` with the two boundary charts. -/
instance instChartedSpaceUnitInterval : ChartedSpace UnitIntervalModel UnitInterval where
  atlas := {unitLeftChart, unitRightChart}
  chartAt t := if t.1 < 1 then unitLeftChart else unitRightChart
  mem_chart_source t := by
    by_cases h : t.1 < 1
    · rw [if_pos h]; exact h
    · rw [if_neg h]; change (0 : ℝ) < t.1; linarith [t.2.2]
  chart_mem_atlas t := by
    by_cases h : t.1 < 1
    · rw [if_pos h]; exact Or.inl rfl
    · rw [if_neg h]; exact Or.inr rfl

private lemma unitInterval_flip_eq
    {e₁ e₂ : OpenPartialHomeomorph UnitInterval UnitIntervalModel}
    (hflip : (e₁ = unitLeftChart ∧ e₂ = unitRightChart) ∨ (e₁ = unitRightChart ∧ e₂ = unitLeftChart))
    {q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ ((𝓡 0).prod (𝓡∂ 1)).symm ⁻¹' (e₁.symm.trans e₂).source ∩ range ((𝓡 0).prod (𝓡∂ 1))) :
    (((𝓡 0).prod (𝓡∂ 1)) ∘ (e₁.symm.trans e₂) ∘ ((𝓡 0).prod (𝓡∂ 1)).symm) q = (0, unitVec1 - q.2) := by
  rcases hq with ⟨hsrc, ⟨p, rfl⟩⟩
  have hli : ((𝓡 0).prod (𝓡∂ 1)).symm (((𝓡 0).prod (𝓡∂ 1)) p) = p := ((𝓡 0).prod (𝓡∂ 1)).left_inv p
  have hsrc' : p ∈ (e₁.symm.trans e₂).source := by
    change ((𝓡 0).prod (𝓡∂ 1)).symm (((𝓡 0).prod (𝓡∂ 1)) p) ∈ (e₁.symm.trans e₂).source at hsrc
    rwa [hli] at hsrc
  have hlt1 : p.2.1 0 < 1 := by rcases hflip with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hsrc'.1
  have hpos : 0 < p.2.1 0 := by
    rcases hflip with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 : 0 < min (p.2.1 0) 1 := hsrc'.2; rwa [min_eq_left hlt1.le] at h2
    · have h2 : max (1 - p.2.1 0) 0 < 1 := hsrc'.2; rw [max_eq_left (by linarith)] at h2; linarith
  refine Prod.ext (Subsingleton.elim _ _) ?_
  ext i; rw [Subsingleton.elim i 0]
  simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
  rw [hli]
  rcases hflip with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change max (1 - min (p.2.1 0) 1) 0 = 1 - p.2.1 0
    rw [min_eq_left hlt1.le, max_eq_left (by linarith)]
  · change max (max (1 - p.2.1 0) 0) 0 = 1 - p.2.1 0
    have h1 : max (1 - p.2.1 0) 0 = 1 - p.2.1 0 := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith)]

/-- `[0, 1]` is a `C^∞` smooth 1-manifold with boundary modelled on `(𝓡 0).prod (𝓡∂ 1)`. -/
instance instIsManifoldUnitInterval : IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ UnitInterval := by
  let J := (𝓡 0).prod (𝓡∂ 1)
  refine isManifold_of_contDiffOn J ∞ UnitInterval ?_
  rintro c₁ c₂ (rfl | rfl) (rfl | rfl)
  · exact contDiffOn_id.congr fun q ⟨hsrc, hrg⟩ ↦ by
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
        unitLeftChart.right_inv hsrc.1, J.right_inv hrg, id_eq]
  · exact (contDiff_const.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn.congr
      fun q hq ↦ unitInterval_flip_eq (Or.inl ⟨rfl, rfl⟩) hq
  · exact (contDiff_const.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn.congr
      fun q hq ↦ unitInterval_flip_eq (Or.inr ⟨rfl, rfl⟩) hq
  · exact contDiffOn_id.congr fun q ⟨hsrc, hrg⟩ ↦ by
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
        unitRightChart.right_inv hsrc.1, J.right_inv hrg, id_eq]

private lemma det_neg_snd_halfSpace :
    (((0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)).prodMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] _).det = -1 := by
  have hdet := det_blockUpper_halfSpace
    ((0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)).prodMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))))
    (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))
    (fun v ↦ by simp [Subsingleton.elim v 0])
  have h0eq : (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0)) := by
    ext v i; exact Fin.elim0 i
  have hdet1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0))).det = 1 := LinearMap.det_id
  rw [hdet, h0eq, hdet1]; simp [unitVec1]

/-- Oriented 2-chart atlas on `[0, 1]` with `unitLeftChart` positively oriented (`+1`) and
`unitRightChart` negatively oriented (`-1`). -/
def unitIntervalOrientedAtlas : OrientedAtlas ((𝓡 0).prod (𝓡∂ 1)) UnitInterval where
  ι := Bool
  chart b := if b then unitRightChart else unitLeftChart
  mem_atlas b := by cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
  covers t := by
    by_cases h : t.1 < 1
    · exact ⟨false, h⟩
    · exact ⟨true, by change (0 : ℝ) < t.1; linarith [t.2.2]⟩
  sign b := if b then -1 else 1
  oriented i j p hp := by
    let J := (𝓡 0).prod (𝓡∂ 1)
    have hself : ∀ (e : OpenPartialHomeomorph UnitInterval UnitIntervalModel) (s : ℤˣ)
        (q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))
        (hq : q ∈ (J.extendCoordChange e e).source),
        0 < ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) * (fderivWithin ℝ (J.extendCoordChange e e) (halfPosSet 0) q).det := by
      intro e s q hq
      have hnhds : (J.extendCoordChange e e).source ∈ 𝓝[halfPosSet 0] q := by
        have hw : (e.extend J).symm q ∈ e.source := by
          have := (e.extend J).map_target hq.1; rwa [e.extend_source] at this
        exact (e.extend J).right_inv hq.1 ▸ J.extendCoordChange_source_mem_nhdsWithin' hw hw
      have hev : (J.extendCoordChange e e : _ → _) =ᶠ[𝓝[halfPosSet 0] q] id := by
        filter_upwards [hnhds] with z hz
        exact (e.extend J).right_inv hz.1
      have hfd : fderivWithin ℝ (J.extendCoordChange e e) (halfPosSet 0) q = ContinuousLinearMap.id ℝ _ := by
        rw [hev.fderivWithin_eq ((e.extend J).right_inv hq.1)]
        exact fderivWithin_id (J.uniqueDiffOn q (e.extend_target_subset_range hq.1))
      have hdet_id : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))).det = 1 :=
        LinearMap.det_id
      rw [hfd, hdet_id]
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
    have hflip : ∀ (e₁ e₂ : OpenPartialHomeomorph UnitInterval UnitIntervalModel)
        (hf : (e₁ = unitLeftChart ∧ e₂ = unitRightChart) ∨ (e₁ = unitRightChart ∧ e₂ = unitLeftChart))
        (q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))
        (hq : q ∈ (J.extendCoordChange e₁ e₂).source),
        (fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet 0) q).det = -1 := by
      intro e₁ e₂ hf q hq
      have hnhds : (J.extendCoordChange e₁ e₂).source ∈ 𝓝[halfPosSet 0] q := by
        have hw1 : (e₁.extend J).symm q ∈ e₁.source := by
          have := (e₁.extend J).map_target hq.1; rwa [e₁.extend_source] at this
        have hw2 : (e₁.extend J).symm q ∈ e₂.source := by have := hq.2; rwa [e₂.extend_source] at this
        exact (e₁.extend J).right_inv hq.1 ▸ J.extendCoordChange_source_mem_nhdsWithin' hw1 hw2
      have hmem_src : ∀ z ∈ (J.extendCoordChange e₁ e₂).source,
          z ∈ J.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J := fun z hz ↦
        ⟨⟨hz.1.2, by have := hz.2; rwa [e₂.extend_source] at this⟩, e₁.extend_target_subset_range hz.1⟩
      have hev : (J.extendCoordChange e₁ e₂ : _ → _) =ᶠ[𝓝[halfPosSet 0] q]
          fun z ↦ ((0 : EuclideanSpace ℝ (Fin 0)), unitVec1 - z.2) := by
        filter_upwards [hnhds] with z hz
        exact unitInterval_flip_eq hf (hmem_src z hz)
      have hdiff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦
          ((0 : EuclideanSpace ℝ (Fin 0)), unitVec1 - z.2))
          ((0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] _).prodMap (-ContinuousLinearMap.id ℝ _)) q := by
        have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦
            (0 : EuclideanSpace ℝ (Fin 0))) (0 : _ →L[ℝ] _) q := hasFDerivAt_const _ q
        have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦
            unitVec1 - z.2) (-ContinuousLinearMap.snd ℝ _ _) q := by
          have hsub := (hasFDerivAt_const unitVec1 q).sub (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) (F := EuclideanSpace ℝ (Fin 1)) (p := q))
          rwa [zero_sub] at hsub
        have hprod := h1.prodMk h2
        have hlin : (0 : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 0)).prod
            (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 1))) =
            (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)).prodMap
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
          ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp
        rwa [hlin] at hprod
      have hfd : fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet 0) q =
          (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] _).prodMap (-ContinuousLinearMap.id ℝ _) := by
        rw [hev.fderivWithin_eq (unitInterval_flip_eq hf (hmem_src q hq))]
        exact hdiff.hasFDerivWithinAt.fderivWithin (J.uniqueDiffOn q (e₁.extend_target_subset_range hq.1))
      rw [hfd]; exact det_neg_snd_halfSpace
    cases i <;> cases j
    · exact hself unitLeftChart 1 p hp
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [hflip unitLeftChart unitRightChart (Or.inl ⟨rfl, rfl⟩) p hp]; norm_num
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [hflip unitRightChart unitLeftChart (Or.inr ⟨rfl, rfl⟩) p hp]; norm_num
    · exact hself unitRightChart (-1) p hp

/-- `[0, 1]` packaged as a compact oriented 1-manifold with boundary. -/
def unitIntervalOriented : OrientedCompactManifoldWithBoundary 0 where
  carrier := UnitInterval
  orientedAtlas := unitIntervalOrientedAtlas

/-! ### 2. Smooth 0-Forms and Stokes' Theorem Recovering FTC -/

/-- Smooth 0-form on `[0, 1]` induced by any `C^∞` function `g : ℝ → ℝ`. -/
def unitIntervalZeroForm (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    DiffForm ((𝓡 0).prod (𝓡∂ 1)) UnitInterval 0 where
  toFun t := ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) t) (Fin 0) (g t.1)
  smooth_in_chart e he := by
    let J := (𝓡 0).prod (𝓡∂ 1)
    let c₀ : ℝ →L[ℝ] ((EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) [⋀^Fin 0]→L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (ContinuousAlternatingMap.constOfIsEmpty ℝ
          (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) (Fin 0) (1 : ℝ))
    have hc₀ : ∀ r : ℝ, c₀ r = ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) r := fun r ↦ by
      ext v; simp [c₀]
    rcases he with rfl | rfl
    · refine (c₀.contDiff.comp (hg.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd))).contDiffOn.congr ?_
      intro p hp
      rcases (unitLeftChart.extend_target_subset_range (I := J) hp) with ⟨q, rfl⟩
      have hlt : q.2.1 0 < 1 := by have h2 : (J.symm (J q)).2.1 0 < 1 := hp.2; rwa [J.left_inv] at h2
      ext v; change g (min ((J.symm (J q)).2.1 0) 1) = (c₀ (g (q.2.1 0))) v
      rw [J.left_inv, hc₀, min_eq_left hlt.le]; rfl
    · refine (c₀.contDiff.comp (hg.comp ((contDiff_const (c := (1 : ℝ))).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)))).contDiffOn.congr ?_
      intro p hp
      rcases (unitRightChart.extend_target_subset_range (I := J) hp) with ⟨q, rfl⟩
      have hlt : q.2.1 0 < 1 := by have h2 : (J.symm (J q)).2.1 0 < 1 := hp.2; rwa [J.left_inv] at h2
      ext v; change g (max (1 - (J.symm (J q)).2.1 0) 0) = (c₀ (g (1 - q.2.1 0))) v
      rw [J.left_inv, hc₀, max_eq_left (by linarith)]; rfl

private lemma volume_univ_fin0 :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 0)
  rw [← Set.preimage_univ (f := WithLp.ofLp (p := 2)),
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  simp

private lemma integral_fin0 (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 0), f x = f 0 := by
  have hconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  rw [hconst, integral_const, smul_eq_mul, Measure.real, volume_univ_fin0, ENNReal.toReal_one, one_mul]

/-- The integral of `d(g)` over the oriented unit interval `[0, 1]` equals `∫_0^1 g'(t) dt`. -/
theorem unitInterval_integralForm_extDeriv (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    integralFormW unitIntervalOriented (extDeriv (unitIntervalZeroForm g hg)) =
      ∫ t in (0 : ℝ)..1, deriv g t := by
  let J := (𝓡 0).prod (𝓡∂ 1)
  let ρ : SmoothPartitionOfUnity Bool J UnitInterval :=
    Classical.choose (exists_pou_subordinate J unitIntervalOrientedAtlas)
  have hρ := Classical.choose_spec (exists_pou_subordinate J unitIntervalOrientedAtlas)
  change integralForm J (halfSpaceBasis 0) unitIntervalOrientedAtlas (extDeriv (unitIntervalZeroForm g hg)) = _
  rw [integralForm_eq_withPOU J (halfSpaceBasis 0) (isClosed_halfPosSet 0)
    unitIntervalOrientedAtlas ρ hρ (extDeriv (unitIntervalZeroForm g hg))]
  unfold integralFormWithPOU
  change ∑ᶠ i : Bool, chartIntegral J (halfSpaceBasis 0) (if i then unitRightChart else unitLeftChart)
      (if i then -1 else 1) (DiffForm.smulFun (ρ i) (extDeriv (unitIntervalZeroForm g hg))) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  have hprod_int : ∀ (f : ℝ → ℝ),
      ∫ p in (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ
        {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < 1}, f (p.2 0) =
      ∫ s in Set.Ico (0 : ℝ) 1, f s := fun f ↦ by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hmul : (fun p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ f (p.2 0)) =
        fun p ↦ (1 : ℝ) * f (p.2 0) := by ext p; rw [one_mul]
    rw [hmul, MeasureTheory.integral_prod_mul (f := fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ))
      (g := fun t : EuclideanSpace ℝ (Fin 1) ↦ f (t 0)), integral_fin0, one_mul]
    have hpre : euclidFin1Equiv ⁻¹' Set.Ico (0 : ℝ) 1 = {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < 1} := by
      ext t; rfl
    rw [← hpre, ← volume_preserving_euclidFin1Equiv.setIntegral_preimage_emb
      euclidFin1Equiv.measurableEmbedding f (Set.Ico 0 1)]; rfl
  have htgt_eq : ∀ e : OpenPartialHomeomorph UnitInterval UnitIntervalModel,
      e.target = {p : UnitIntervalModel | p.2.1 0 < 1} →
      (e.extend J).target =
        (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < 1} := by
    intro e htgt
    ext ⟨x, t⟩; simp only [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
      true_and, htgt]
    constructor
    · rintro ⟨h1, ⟨p, hp⟩⟩
      have ht_eq : t = p.2.1 := (Prod.ext_iff.mp hp).2.symm
      rw [← hp, J.left_inv] at h1
      rw [ht_eq]; exact ⟨p.2.2, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨?_, (mem_halfPosSet_iff (x, t)).mpr h0⟩
      change (J.symm (x, t)).2.1 0 < 1
      have hq : J.symm (x, t) = (x, ⟨t, h0⟩) := J.left_inv (x, ⟨t, h0⟩)
      rw [hq]; exact h1
  have hL_tgt := htgt_eq unitLeftChart rfl
  have hR_tgt := htgt_eq unitRightChart rfl
  have hd_left : ∀ p ∈ (unitLeftChart.extend J).target,
      (formInChart J (extDeriv (unitIntervalZeroForm g hg)) unitLeftChart p) (halfSpaceBasis 0) = deriv g (p.2 0) := by
    intro p hp
    rw [formInChart_extDeriv _ (IsManifold.subset_maximalAtlas (Or.inl rfl)) hp]; unfold euclidExtDeriv
    have hnhds : (unitLeftChart.extend J).target ∈ 𝓝[halfPosSet 0] p := by
      have hw : (unitLeftChart.extend J).symm p ∈ unitLeftChart.source := by
        have := (unitLeftChart.extend J).map_target hp; rwa [unitLeftChart.extend_source] at this
      exact (unitLeftChart.extend J).right_inv hp ▸ unitLeftChart.extend_target_mem_nhdsWithin hw
    let c₀ : ℝ →L[ℝ] ((EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) [⋀^Fin 0]→L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ))
    let ψ : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) → _ := fun q ↦ c₀ (g (q.2 0))
    have hev : formInChart J (unitIntervalZeroForm g hg) unitLeftChart =ᶠ[𝓝[halfPosSet 0] p] ψ := by
      filter_upwards [hnhds] with q hq
      have hlt : q.2 0 < 1 := (hL_tgt ▸ hq).2.2
      rcases (unitLeftChart.extend_target_subset_range (I := J) hq) with ⟨r, rfl⟩
      have hlt' : r.2.1 0 < 1 := hlt
      ext v; change g (min ((J.symm (J r)).2.1 0) 1) = (c₀ (g (r.2.1 0))) v
      rw [J.left_inv, min_eq_left hlt'.le]; simp [c₀]
    rw [hev.extDerivWithin_eq_of_mem (unitLeftChart.extend_target_subset_range hp)]
    have hdiff_s : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ g (q.2 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (p.2 0))).comp
          (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _))) p := by
      have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0)
          (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)) p := coordZeroCLM.hasFDerivAt.comp p hasFDerivAt_snd
      have h2 := (hg.differentiable (by simp) (p.2 0)).hasDerivAt.hasFDerivAt
      exact h2.comp p h1
    have hdiff : HasFDerivAt ψ
        (c₀.comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (p.2 0))).comp
          (coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)))) p :=
      c₀.hasFDerivAt.comp p hdiff_s
    rw [extDerivWithin_apply hdiff.hasFDerivWithinAt.differentiableWithinAt (J.uniqueDiffOn p (unitLeftChart.extend_target_subset_range hp))]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    have hfun : (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦
        (ψ q) ((0 : Fin 1).removeNth (halfSpaceBasis 0))) = fun q ↦ g (q.2 0) := by
      ext q; simp [ψ, c₀]
    rw [hfun, hdiff_s.hasFDerivWithinAt.fderivWithin (J.uniqueDiffOn p (unitLeftChart.extend_target_subset_range hp))]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, halfSpaceBasis_last 0]
    simp [unitVec1]
  have hd_right : ∀ p ∈ (unitRightChart.extend J).target,
      (formInChart J (extDeriv (unitIntervalZeroForm g hg)) unitRightChart p) (halfSpaceBasis 0) =
        -deriv g (1 - p.2 0) := by
    intro p hp
    rw [formInChart_extDeriv _ (IsManifold.subset_maximalAtlas (Or.inr rfl)) hp]; unfold euclidExtDeriv
    have hnhds : (unitRightChart.extend J).target ∈ 𝓝[halfPosSet 0] p := by
      have hw : (unitRightChart.extend J).symm p ∈ unitRightChart.source := by
        have := (unitRightChart.extend J).map_target hp; rwa [unitRightChart.extend_source] at this
      exact (unitRightChart.extend J).right_inv hp ▸ unitRightChart.extend_target_mem_nhdsWithin hw
    let c₀ : ℝ →L[ℝ] ((EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) [⋀^Fin 0]→L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ))
    let ψ : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) → _ := fun q ↦ c₀ (g (1 - q.2 0))
    have hev : formInChart J (unitIntervalZeroForm g hg) unitRightChart =ᶠ[𝓝[halfPosSet 0] p] ψ := by
      filter_upwards [hnhds] with q hq
      have hlt : q.2 0 < 1 := (hR_tgt ▸ hq).2.2
      rcases (unitRightChart.extend_target_subset_range (I := J) hq) with ⟨r, rfl⟩
      have hlt' : r.2.1 0 < 1 := hlt
      ext v; change g (max (1 - (J.symm (J r)).2.1 0) 0) = (c₀ (g (1 - r.2.1 0))) v
      rw [J.left_inv, max_eq_left (by linarith)]; simp [c₀]
    rw [hev.extDerivWithin_eq_of_mem (unitRightChart.extend_target_subset_range hp)]
    have hdiff_s : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ g (1 - q.2 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (1 - p.2 0))).comp
          (-(coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)))) p := by
      have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦ 1 - q.2 0)
          (-(coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _))) p := by
        have hsub := (hasFDerivAt_const (1 : ℝ) p).sub
          (coordZeroCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0))
            (F := EuclideanSpace ℝ (Fin 1)) (p := p)))
        rwa [zero_sub] at hsub
      have h2 := (hg.differentiable (by simp) (1 - p.2 0)).hasDerivAt.hasFDerivAt
      exact h2.comp p h1
    have hdiff : HasFDerivAt ψ
        (c₀.comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (1 - p.2 0))).comp
          (-(coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _))))) p :=
      c₀.hasFDerivAt.comp p hdiff_s
    rw [extDerivWithin_apply hdiff.hasFDerivWithinAt.differentiableWithinAt (J.uniqueDiffOn p (unitRightChart.extend_target_subset_range hp))]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    have hfun : (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) ↦
        (ψ q) ((0 : Fin 1).removeNth (halfSpaceBasis 0))) = fun q ↦ g (1 - q.2 0) := by
      ext q; simp [ψ, c₀]
    rw [hfun, hdiff_s.hasFDerivWithinAt.fderivWithin (J.uniqueDiffOn p (unitRightChart.extend_target_subset_range hp))]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, halfSpaceBasis_last 0]
    simp [unitVec1]
  let φL : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ false ⟨s, hs⟩ * deriv g s else 0
  let φR : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ true ⟨s, hs⟩ * deriv g s else 0
  have htermL : chartIntegral J (halfSpaceBasis 0) unitLeftChart 1
      (DiffForm.smulFun (ρ false) (extDeriv (unitIntervalZeroForm g hg))) = ∫ s in Set.Ico (0 : ℝ) 1, φL s := by
    simp only [chartIntegral, Units.val_one, Int.cast_one, one_mul]
    have hcongr : EqOn (fun p ↦ (formInChart J (DiffForm.smulFun (ρ false) (extDeriv (unitIntervalZeroForm g hg)))
        unitLeftChart p) (halfSpaceBasis 0)) (fun p ↦ φL (p.2 0)) (unitLeftChart.extend J).target := fun p hp ↦ by
      have h01 : p.2 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨(hL_tgt ▸ hp).2.1, (hL_tgt ▸ hp).2.2.le⟩
      have hpt : (unitLeftChart.extend J).symm p = ⟨p.2 0, h01⟩ := by
        ext1; rcases (unitLeftChart.extend_target_subset_range (I := J) hp) with ⟨r, rfl⟩
        change min ((J.symm (J r)).2.1 0) 1 = r.2.1 0; rw [J.left_inv]; exact min_eq_left h01.2
      change ρ false ((unitLeftChart.extend J).symm p) *
        (formInChart J (extDeriv (unitIntervalZeroForm g hg)) unitLeftChart p) (halfSpaceBasis 0) = φL (p.2 0)
      rw [hpt, hd_left p hp]; dsimp only [φL]; rw [dif_pos h01]
    rw [setIntegral_congr_fun (measurableSet_extend_target J (isClosed_halfPosSet 0) unitLeftChart) hcongr,
      hL_tgt, hprod_int]
  have htermR : chartIntegral J (halfSpaceBasis 0) unitRightChart (-1)
      (DiffForm.smulFun (ρ true) (extDeriv (unitIntervalZeroForm g hg))) = ∫ s in Set.Ioc (0 : ℝ) 1, φR s := by
    simp only [chartIntegral, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    have hcongr : EqOn (fun p ↦ (formInChart J (DiffForm.smulFun (ρ true) (extDeriv (unitIntervalZeroForm g hg)))
        unitRightChart p) (halfSpaceBasis 0)) (fun p ↦ -φR (1 - p.2 0)) (unitRightChart.extend J).target := fun p hp ↦ by
      have h01 : 1 - p.2 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(hR_tgt ▸ hp).2.2], by linarith [(hR_tgt ▸ hp).2.1]⟩
      have hpt : (unitRightChart.extend J).symm p = ⟨1 - p.2 0, h01⟩ := by
        ext1; rcases (unitRightChart.extend_target_subset_range (I := J) hp) with ⟨r, rfl⟩
        change max (1 - (J.symm (J r)).2.1 0) 0 = 1 - r.2.1 0; rw [J.left_inv]; exact max_eq_left h01.1
      change ρ true ((unitRightChart.extend J).symm p) *
        (formInChart J (extDeriv (unitIntervalZeroForm g hg)) unitRightChart p) (halfSpaceBasis 0) = -φR (1 - p.2 0)
      rw [hpt, hd_right p hp]; dsimp only [φR]; rw [dif_pos h01]; ring
    rw [setIntegral_congr_fun (measurableSet_extend_target J (isClosed_halfPosSet 0) unitRightChart) hcongr,
      hR_tgt, integral_neg, neg_neg, hprod_int (fun s ↦ φR (1 - s))]
    have hsub : (fun s : ℝ ↦ 1 - s) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
      ext s; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hsub, ← (Measure.measurePreserving_sub_left volume (1 : ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding φR (Set.Ioc 0 1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htermL, htermR, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_φ : ∀ (b : Bool), IntervalIntegrable (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      ρ b ⟨s, hs⟩ * deriv g s else 0) volume 0 1 := fun b ↦ by
    have hcont : ContinuousOn (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ b ⟨s, hs⟩ * deriv g s else 0) (Set.Icc 0 1) := by
      refine ContinuousOn.congr (f := fun s ↦ (if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ b ⟨s, hs⟩ else 0) * deriv g s) ?_
        (fun s hs ↦ by simp [hs])
      have hρ_cont : ContinuousOn (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ b ⟨s, hs⟩ else 0) (Set.Icc 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (ρ b).2.continuous.congr fun ⟨s, hs⟩ ↦ by
          change _ = if hs : s ∈ Set.Icc (0 : ℝ) 1 then ρ b ⟨s, hs⟩ else 0
          rw [dif_pos hs]; rfl
      exact hρ_cont.mul ((hg.continuous_deriv (by simp)).continuousOn)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_add (hint_φ true) (hint_φ false)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
  rw [dif_pos hs', dif_pos hs', ← add_mul]
  have hsum : ρ true ⟨s, hs'⟩ + ρ false ⟨s, hs'⟩ = 1 := by
    have h1 := ρ.sum_eq_one (x := (⟨s, hs'⟩ : UnitInterval)) (mem_univ _)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
  rw [hsum, one_mul]

/-- The boundary integral of a smooth 0-form `g` over `∂[0, 1]` equals `g 1 - g 0`. -/
theorem unitInterval_boundary_integral (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    integralFormClosed (boundaryOf unitIntervalOriented)
      (pullbackForm (boundaryIncl unitIntervalOriented) contMDiff_boundary_val (unitIntervalZeroForm g hg)) =
      g 1 - g 0 := by
  let J := (𝓡 0).prod (𝓡∂ 1)
  have h0_bd : J.IsBoundaryPoint (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : UnitInterval) := by
    rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := unitLeftChart) (Or.inl rfl) (by change (0 : ℝ) < 1; norm_num)]
    ext i; rw [Subsingleton.elim i 0]; change max (0 : ℝ) 0 = 0; simp
  have h1_bd : J.IsBoundaryPoint (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : UnitInterval) := by
    rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := unitRightChart) (Or.inr rfl) (by change (0 : ℝ) < 1; norm_num)]
    ext i; rw [Subsingleton.elim i 0]; change max (1 - (1 : ℝ)) 0 = 0; simp
  let q₀ : J.boundary UnitInterval := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, h0_bd⟩
  let q₁ : J.boundary UnitInterval := ⟨⟨1, ⟨zero_le_one, le_rfl⟩⟩, h1_bd⟩
  have hne : Nonempty (J.boundary UnitInterval) := ⟨q₀⟩
  let O_bdy := boundaryOrientedAtlasOf (Classical.choice hne) unitIntervalOrientedAtlas
  have hO_eq : boundaryOrientedAtlas unitIntervalOrientedAtlas = O_bdy := by
    dsimp only [boundaryOrientedAtlas]; rw [dif_pos hne]
  change integralForm (𝓡 0) (stdBasis 0) (boundaryOrientedAtlas unitIntervalOrientedAtlas)
    (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval) contMDiff_boundary_val
      (unitIntervalZeroForm g hg)) = _
  rw [hO_eq]
  let ρ := Classical.choose (exists_pou_subordinate (𝓡 0) O_bdy)
  have hρ := Classical.choose_spec (exists_pou_subordinate (𝓡 0) O_bdy)
  rw [integralForm_eq_withPOU (𝓡 0) (stdBasis 0) (isClosed_range_euclidean 0) O_bdy ρ hρ _]
  unfold integralFormWithPOU
  have hfinsum_bool : ∀ (f : Bool → ℝ), (∑ᶠ b : Bool, f b) = f true + f false := fun f ↦ by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  have hsum_bdy : (∑ᶠ i : O_bdy.ι, chartIntegral (𝓡 0) (stdBasis 0) (O_bdy.chart i) (O_bdy.sign i)
        (DiffForm.smulFun (ρ i) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
          contMDiff_boundary_val (unitIntervalZeroForm g hg)))) =
      chartIntegral (𝓡 0) (stdBasis 0) (O_bdy.chart (true : Bool)) (O_bdy.sign (true : Bool))
        (DiffForm.smulFun (ρ (true : Bool)) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
          contMDiff_boundary_val (unitIntervalZeroForm g hg))) +
      chartIntegral (𝓡 0) (stdBasis 0) (O_bdy.chart (false : Bool)) (O_bdy.sign (false : Bool))
        (DiffForm.smulFun (ρ (false : Bool)) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
          contMDiff_boundary_val (unitIntervalZeroForm g hg))) :=
    hfinsum_bool (fun b : Bool ↦ chartIntegral (𝓡 0) (stdBasis 0) (O_bdy.chart b) (O_bdy.sign b)
      (DiffForm.smulFun (ρ b) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
        contMDiff_boundary_val (unitIntervalZeroForm g hg))))
  rw [hsum_bdy]
  have hL_src : ∀ q : J.boundary UnitInterval, q ∈ (O_bdy.chart false).source ↔ q = q₀ := fun q ↦ by
    constructor
    · intro hq
      have h0 : (unitLeftChart q.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero (Or.inl rfl) hq).mp q.2
      have hv : q.1.1 = 0 := by
        have hval := congrArg (fun t : EuclideanHalfSpace 1 ↦ t.1 0) h0
        change max q.1.1 0 = 0 at hval; rwa [max_eq_left q.1.2.1] at hval
      exact Subtype.ext (Subtype.ext hv)
    · rintro rfl; change (0 : ℝ) < 1; norm_num
  have hR_src : ∀ q : J.boundary UnitInterval, q ∈ (O_bdy.chart true).source ↔ q = q₁ := fun q ↦ by
    constructor
    · intro hq
      have h0 : (unitRightChart q.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero (Or.inr rfl) hq).mp q.2
      have hv : q.1.1 = 1 := by
        have hval := congrArg (fun t : EuclideanHalfSpace 1 ↦ t.1 0) h0
        change max (1 - q.1.1) 0 = 0 at hval; rw [max_eq_left (by linarith [q.1.2.2])] at hval; linarith
      exact Subtype.ext (Subtype.ext hv)
    · rintro rfl; change (0 : ℝ) < 1; norm_num
  have hρ_sum_pt : ∀ q : J.boundary UnitInterval, ρ (true : Bool) q + ρ (false : Bool) q = 1 := fun q ↦ by
    have hsum := ρ.sum_eq_one (x := q) (mem_univ _)
    have hfin : (∑ᶠ i : O_bdy.ι, ρ i q) = ρ (true : Bool) q + ρ (false : Bool) q :=
      hfinsum_bool (fun b : Bool ↦ ρ b q)
    linarith
  have hρ_q0 : ρ (false : Bool) q₀ = 1 := by
    have hnot : q₀ ∉ (O_bdy.chart (true : Bool)).source := by
      rw [hR_src]; intro h; have := congrArg (fun q : J.boundary UnitInterval ↦ q.1.1) h; norm_num at this
    have h0 : ρ (true : Bool) q₀ = 0 := by by_contra hne0; exact hnot (hρ (true : Bool) (subset_tsupport _ hne0))
    linarith [hρ_sum_pt q₀]
  have hρ_q1 : ρ (true : Bool) q₁ = 1 := by
    have hnot : q₁ ∉ (O_bdy.chart (false : Bool)).source := by
      rw [hL_src]; intro h; have := congrArg (fun q : J.boundary UnitInterval ↦ q.1.1) h; norm_num at this
    have h0 : ρ (false : Bool) q₁ = 0 := by by_contra hne0; exact hnot (hρ (false : Bool) (subset_tsupport _ hne0))
    linarith [hρ_sum_pt q₁]
  have htgtL : ((O_bdy.chart false).extend (𝓡 0)).target = Set.univ := by
    ext x; simp only [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage, mem_univ, iff_true]
    exact ⟨by change (0 : ℝ) < 1; norm_num, mem_range_self x⟩
  have htgtR : ((O_bdy.chart true).extend (𝓡 0)).target = Set.univ := by
    ext x; simp only [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage, mem_univ, iff_true]
    exact ⟨by change (0 : ℝ) < 1; norm_num, mem_range_self x⟩
  have hsymmL : ((O_bdy.chart false).extend (𝓡 0)).symm 0 = q₀ := by
    have hx : ((0, (0 : EuclideanHalfSpace 1)) : UnitIntervalModel) ∈ unitLeftChart.target := by change (0 : ℝ) < 1; norm_num
    ext1; exact (boundaryChartOf_symm_val (Classical.choice hne) unitLeftChart (Or.inl rfl) hx).trans (by ext1; simp [unitLeftChart, q₀])
  have hsymmR : ((O_bdy.chart true).extend (𝓡 0)).symm 0 = q₁ := by
    have hx : ((0, (0 : EuclideanHalfSpace 1)) : UnitIntervalModel) ∈ unitRightChart.target := by change (0 : ℝ) < 1; norm_num
    ext1; exact (boundaryChartOf_symm_val (Classical.choice hne) unitRightChart (Or.inr rfl) hx).trans (by ext1; simp [unitRightChart, q₁])
  simp only [chartIntegral, htgtL, htgtR, setIntegral_univ, integral_fin0]
  have hvL : (formInChart (𝓡 0) (DiffForm.smulFun (ρ false) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
      contMDiff_boundary_val (unitIntervalZeroForm g hg))) (O_bdy.chart false) 0) (stdBasis 0) = g 0 := by
    change ρ false (((O_bdy.chart false).extend (𝓡 0)).symm 0) * g ((((O_bdy.chart false).extend (𝓡 0)).symm 0).1.1) = g 0
    rw [hsymmL, hρ_q0, one_mul]
  have hvR : (formInChart (𝓡 0) (DiffForm.smulFun (ρ true) (pullbackForm (Subtype.val : J.boundary UnitInterval → UnitInterval)
      contMDiff_boundary_val (unitIntervalZeroForm g hg))) (O_bdy.chart true) 0) (stdBasis 0) = g 1 := by
    change ρ true (((O_bdy.chart true).extend (𝓡 0)).symm 0) * g ((((O_bdy.chart true).extend (𝓡 0)).symm 0).1.1) = g 1
    rw [hsymmR, hρ_q1, one_mul]
  have hsL : ((O_bdy.sign false : ℤ) : ℝ) = -1 := by
    change ((((-1 : ℤˣ) ^ 1 * (1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) = -1; norm_num
  have hsR : ((O_bdy.sign true : ℤ) : ℝ) = 1 := by
    change ((((-1 : ℤˣ) ^ 1 * (-1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) = 1; norm_num
  rw [hvL, hvR, hsL, hsR]; ring

/-- Dimension `d = 0` Stokes' theorem on `[0, 1]` recovers the Fundamental Theorem of Calculus. -/
theorem unitInterval_stokes_ftc (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 := by
  rw [← unitInterval_integralForm_extDeriv g hg, ← unitInterval_boundary_integral g hg]
  exact manifold_stokes_bundled unitIntervalOriented (unitIntervalZeroForm g hg)

/-- Concrete non-vacuous `d = 0` Stokes evaluation: `∫_{[0,1]} d(t) = 1`. -/
theorem unitInterval_stokes_id_witness :
    integralFormW unitIntervalOriented (extDeriv (unitIntervalZeroForm id contDiff_id)) = 1 := by
  rw [manifold_stokes_bundled unitIntervalOriented (unitIntervalZeroForm id contDiff_id),
    unitInterval_boundary_integral id contDiff_id]; norm_num

end SymmetryPhysics.Topology.GeometricBordism
