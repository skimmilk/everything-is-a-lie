/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ZeroPreimageManifold
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Collared Smooth Bordism from a Transverse Homotopy

Given two transverse ball-supported maps `h₀, h₁ : ℝ^{n+k} → MO(k, N)` and a collared transverse
homotopy `G : ℝ × ℝ^{n+k} → MO(k, N)` equal to `h₀` for `t ≤ 1/16`, `h₁` for `t ≥ 15/16`, and
the basepoint outside `ball 0 R`, this file equips the preimage
`HomotopyZeroPreimage G = {(t, x) ∈ [0, 1] × ℝ^{n+k} | G(t, x) ∈ Gr_k(ℝ^N)}` with:

1. A three-family manifold-with-boundary atlas (`sideBordismChart` on the left and right collars,
   and `interiorBordismChart` mapping interior points into `ℝ^n × (0, ∞)` via `Real.exp`).
2. `isManifold_homotopyZeroPreimage`: `IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ (HomotopyZeroPreimage G)`,
   proved uniformly across all 9 transition combinations by factoring each chart into a global
   `C^∞` ambient forward map and a `C^∞` inverse formula into `ℝ × ℝ^{n+k}`.
3. `sideBordismCollar`: explicit smooth left and right `BoundaryCollar`s identifying the boundary
   with `ZeroPreimage h₀ ⊔ ZeroPreimage h₁`.
4. `transverseHomotopyBordism`: the packaged `SmoothBordism (zeroPreimageManifold h₀ T₀) (zeroPreimageManifold h₁ T₁)`.
-/

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

section HomotopyBordism

variable {n k N : ℕ} {G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N)}

/-- Unified collar chart on `HomotopyZeroPreimage G` for the left (`b = false`) or right (`b = true`) end. -/
private def sideBordismChart (b : Bool) {h_s : BallSupportedMO (n + k) k N}
    {T_s : TransverseZeroData h_s.toContinuousMap Set.univ}
    (hG_side : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS b t ≤ 1 → G (t, x) = h_s.toContinuousMap x)
    (x₀ : ZeroPreimage h_s) (c₀ : ZeroPreimageChartData h_s T_s x₀) :
    OpenPartialHomeomorph (HomotopyZeroPreimage G)
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) where
  toFun p := (euclidAddSubEquiv n k (c₀.d.ψ p.1.2).1, mkHalf (collarS b p.1.1) (collarS_nonneg b p.2.1))
  invFun q :=
    if hq : q.1 ∈ (zeroPreimageChart x₀ c₀).target ∧ q.2.1 0 < 1 then
      ⟨(collarT b (q.2.1 0), ((zeroPreimageChart x₀ c₀).symm q.1).1),
        collarT_mem_Icc b q.2.2 hq.2,
        by rw [hG_side _ _ (collarT_mem_Icc b q.2.2 hq.2) (by rw [collarS_collarT]; exact le_of_lt hq.2)]
           exact ((zeroPreimageChart x₀ c₀).symm q.1).2⟩
    else ⟨(collarT b 0, x₀.1), collarT_mem_Icc b le_rfl zero_lt_one,
      by rw [hG_side _ _ (collarT_mem_Icc b le_rfl zero_lt_one) (by rw [collarS_collarT]; exact zero_le_one)]
         exact x₀.2⟩
  source := {p : HomotopyZeroPreimage G | collarS b p.1.1 < 1 ∧ p.1.2 ∈ c₀.d.ψ.source}
  target := (zeroPreimageChart x₀ c₀).target ×ˢ {s : EuclideanHalfSpace 1 | s.1 0 < 1}
  map_source' p hp := by
    have hxs : h_s.toContinuousMap p.1.2 ∈ zeroSection k N := by
      rw [← hG_side p.1.1 p.1.2 p.2.1 (le_of_lt hp.1)]; exact p.2.2
    exact ⟨(zeroPreimageChart x₀ c₀).map_source (x := ⟨p.1.2, hxs⟩) hp.2, hp.1⟩
  map_target' q hq := by
    have hq' : q.1 ∈ (zeroPreimageChart x₀ c₀).target ∧ q.2.1 0 < 1 := hq
    dsimp only; rw [dif_pos hq']
    exact ⟨by change collarS b (collarT b (q.2.1 0)) < 1; rw [collarS_collarT]; exact hq'.2,
      (zeroPreimageChart x₀ c₀).map_target hq'.1⟩
  left_inv' p hp := by
    have hxs : h_s.toContinuousMap p.1.2 ∈ zeroSection k N := by
      rw [← hG_side p.1.1 p.1.2 p.2.1 (le_of_lt hp.1)]; exact p.2.2
    have hq : euclidAddSubEquiv n k (c₀.d.ψ p.1.2).1 ∈ (zeroPreimageChart x₀ c₀).target ∧
        (mkHalf (collarS b p.1.1) (collarS_nonneg b p.2.1)).1 0 < 1 :=
      ⟨(zeroPreimageChart x₀ c₀).map_source (x := ⟨p.1.2, hxs⟩) hp.2, hp.1⟩
    apply Subtype.ext; dsimp only; rw [dif_pos hq]
    exact Prod.ext (by change collarT b ((mkHalf (collarS b p.1.1) _).1 0) = p.1.1; rw [mkHalf_val_zero, collarT_collarS])
      (congrArg Subtype.val ((zeroPreimageChart x₀ c₀).left_inv (x := ⟨p.1.2, hxs⟩) hp.2))
  right_inv' q hq := by
    have hq' : q.1 ∈ (zeroPreimageChart x₀ c₀).target ∧ q.2.1 0 < 1 := hq
    dsimp only; rw [dif_pos hq']
    exact Prod.ext ((zeroPreimageChart x₀ c₀).right_inv hq'.1)
      (by ext i; rw [Subsingleton.elim i 0]; exact collarS_collarT b _)
  open_source := (isOpen_lt ((contDiff_collarS b).continuous.comp (continuous_fst.comp continuous_subtype_val))
    continuous_const).inter (c₀.d.ψ.open_source.preimage (continuous_snd.comp continuous_subtype_val))
  open_target := (zeroPreimageChart x₀ c₀).open_target.prod (isOpen_lt continuous_halfCoord continuous_const)
  continuousOn_toFun :=
    ((euclidAddSubEquiv n k).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (c₀.d.ψ.continuousOn_toFun.comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hp => hp.2))).prodMk
      ((continuous_mkHalfClamped.comp ((contDiff_collarS b).continuous.comp
        (continuous_fst.comp continuous_subtype_val))).continuousOn.congr fun p _ =>
          (mkHalfClamped_eq_mkHalf (collarS_nonneg b p.2.1)).symm)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    refine (((contDiff_collarT b).continuous.comp
      (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_subtype_val.comp ((zeroPreimageChart x₀ c₀).continuousOn_invFun.comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun q => q.2.1))).congr fun q => ?_
    have hq' : q.1.1 ∈ (zeroPreimageChart x₀ c₀).target ∧ q.1.2.1 0 < 1 := q.2
    simp only [Function.comp_apply, Set.domRestrict_apply, dif_pos hq']; rfl

private lemma sideBordismChart_symm_val (b : Bool) {h_s : BallSupportedMO (n + k) k N}
    {T_s : TransverseZeroData h_s.toContinuousMap Set.univ}
    (hG_side : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS b t ≤ 1 → G (t, x) = h_s.toContinuousMap x)
    (x₀ : ZeroPreimage h_s) (c₀ : ZeroPreimageChartData h_s T_s x₀)
    {q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)}
    (hq : q ∈ (sideBordismChart b hG_side x₀ c₀).target) :
    ((sideBordismChart b hG_side x₀ c₀).symm q).1 =
      (collarT b (q.2.1 0), ((zeroPreimageChart x₀ c₀).symm q.1).1) := by
  have hq' : q.1 ∈ (zeroPreimageChart x₀ c₀).target ∧ q.2.1 0 < 1 := hq
  show ((sideBordismChart b hG_side x₀ c₀).invFun q).1 = _
  dsimp only [sideBordismChart]; rw [dif_pos hq']

/-- Interior chart on `HomotopyZeroPreimage G` mapping into `ℝ^n × {s > 0}` via `Real.exp`. -/
private def interiorBordismChart
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (p₀ : HomotopyZeroPreimage G) (c : InteriorZeroChartData TG p₀) :
    OpenPartialHomeomorph (HomotopyZeroPreimage G)
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) where
  toFun p :=
    let v := splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1
    (v.1, mkHalf (Real.exp v.2) (Real.exp_pos _).le)
  invFun q :=
    if hq : 0 < q.2.1 0 ∧
        ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target then
      ⟨(prodRealEquivEuclid (n + k)).symm
        (c.d.ψ.symm ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), 0)), by
        have hsrc := c.d.source_subset (c.d.ψ.map_target hq.2)
        refine ⟨⟨le_of_lt hsrc.2.1, le_of_lt hsrc.2.2⟩, ?_⟩
        rw [mem_zeroSection_iff_tautProjCLM_eq_zero TG.toSmoothNearZeroData hsrc.1]
        have h1 := c.d.eq_pair _ (c.d.ψ.map_target hq.2)
        rw [c.d.ψ.right_inv hq.2] at h1
        exact (congrArg Prod.snd h1).symm⟩
    else p₀
  source := {p : HomotopyZeroPreimage G | prodRealEquivEuclid (n + k) p.1 ∈ c.d.ψ.source}
  target := {q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) |
    0 < q.2.1 0 ∧
    ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target}
  map_source' p hp := by
    have hsrc := c.d.source_subset hp
    have hfz : ((tautProjCLM c.e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
        (prodRealEquivEuclid (n + k) p.1) = 0 := by
      change tautProjCLM c.e (TG.fiberVec ((prodRealEquivEuclid (n + k)).symm (prodRealEquivEuclid (n + k) p.1))) = 0
      rw [(prodRealEquivEuclid (n + k)).symm_apply_apply]
      exact (mem_zeroSection_iff_tautProjCLM_eq_zero TG.toSmoothNearZeroData
        (by simpa [interiorChartOpen] using hsrc.1)).mp p.2.2
    have hpair : c.d.ψ (prodRealEquivEuclid (n + k) p.1) =
        ((c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1, 0) :=
      Prod.ext rfl (by rw [c.d.eq_pair _ hp]; exact hfz)
    refine ⟨Real.exp_pos _, ?_⟩
    change ((splitInteriorEquiv n k).symm ((splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).1,
      Real.log (Real.exp (splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).2)), 0) ∈ c.d.ψ.target
    rw [Real.log_exp, Prod.mk.eta, (splitInteriorEquiv n k).symm_apply_apply, ← hpair]
    exact c.d.ψ.map_source hp
  map_target' q hq := by
    have hq' : 0 < q.2.1 0 ∧
        ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hq
    dsimp only; rw [dif_pos hq']
    change prodRealEquivEuclid (n + k) ((prodRealEquivEuclid (n + k)).symm _) ∈ c.d.ψ.source
    rw [(prodRealEquivEuclid (n + k)).apply_symm_apply]
    exact c.d.ψ.map_target hq'.2
  left_inv' p hp := by
    have hsrc := c.d.source_subset hp
    have hfz : ((tautProjCLM c.e ∘ TG.fiberVec) ∘ (prodRealEquivEuclid (n + k)).symm)
        (prodRealEquivEuclid (n + k) p.1) = 0 := by
      change tautProjCLM c.e (TG.fiberVec ((prodRealEquivEuclid (n + k)).symm (prodRealEquivEuclid (n + k) p.1))) = 0
      rw [(prodRealEquivEuclid (n + k)).symm_apply_apply]
      exact (mem_zeroSection_iff_tautProjCLM_eq_zero TG.toSmoothNearZeroData
        (by simpa [interiorChartOpen] using hsrc.1)).mp p.2.2
    have hpair : c.d.ψ (prodRealEquivEuclid (n + k) p.1) =
        ((c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1, 0) :=
      Prod.ext rfl (by rw [c.d.eq_pair _ hp]; exact hfz)
    have hmem : 0 < Real.exp (splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).2 ∧
        ((splitInteriorEquiv n k).symm ((splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).1,
          Real.log (Real.exp (splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).2)), 0) ∈ c.d.ψ.target :=
      ⟨Real.exp_pos _, by
        rw [Real.log_exp, Prod.mk.eta, (splitInteriorEquiv n k).symm_apply_apply, ← hpair]
        exact c.d.ψ.map_source hp⟩
    apply Subtype.ext; dsimp only; rw [mkHalf_val_zero, dif_pos hmem]
    change (prodRealEquivEuclid (n + k)).symm (c.d.ψ.symm ((splitInteriorEquiv n k).symm
      ((splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).1,
        Real.log (Real.exp (splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1).2)), 0)) = p.1
    rw [Real.log_exp, Prod.mk.eta, (splitInteriorEquiv n k).symm_apply_apply, ← hpair,
      c.d.ψ.left_inv hp, (prodRealEquivEuclid (n + k)).symm_apply_apply]
  right_inv' q hq := by
    have hq' : 0 < q.2.1 0 ∧
        ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hq
    dsimp only; rw [dif_pos hq']
    have h1 : (c.d.ψ (prodRealEquivEuclid (n + k) ((prodRealEquivEuclid (n + k)).symm
        (c.d.ψ.symm ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), 0))))).1 =
        (splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)) := by
      rw [(prodRealEquivEuclid (n + k)).apply_symm_apply, c.d.ψ.right_inv hq'.2]
    dsimp only; rw [h1, (splitInteriorEquiv n k).apply_symm_apply]
    exact Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; exact Real.exp_log hq'.1)
  open_source := c.d.ψ.open_source.preimage ((prodRealEquivEuclid (n + k)).continuous.comp continuous_subtype_val)
  open_target := by
    have hlog : ContinuousOn (fun q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) =>
        ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))))
        {q | 0 < q.2.1 0} :=
      ((splitInteriorEquiv n k).symm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk
          (Real.continuousOn_log.comp (continuous_halfCoord.comp continuous_snd).continuousOn
            fun _ hq => ne_of_gt hq))).prodMk continuousOn_const
    exact hlog.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd))
      c.d.ψ.open_target
  continuousOn_toFun := by
    have hv : ContinuousOn (fun p : HomotopyZeroPreimage G =>
        splitInteriorEquiv n k (c.d.ψ (prodRealEquivEuclid (n + k) p.1)).1)
        {p | prodRealEquivEuclid (n + k) p.1 ∈ c.d.ψ.source} :=
      (splitInteriorEquiv n k).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (c.d.ψ.continuousOn_toFun.comp
          ((prodRealEquivEuclid (n + k)).continuous.comp continuous_subtype_val).continuousOn fun _ hp => hp))
    refine (continuous_fst.comp_continuousOn hv).prodMk ?_
    exact (continuous_mkHalfClamped.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (continuous_snd.comp_continuousOn hv))).congr fun p _ =>
        (mkHalfClamped_eq_mkHalf (Real.exp_pos _).le).symm
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    have hlog : Continuous (fun q : {q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) |
        0 < q.2.1 0 ∧ ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target} =>
        ((splitInteriorEquiv n k).symm (q.1.1, Real.log (q.1.2.1 0)), (0 : EuclideanSpace ℝ (Fin k)))) :=
      ((splitInteriorEquiv n k).symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (Real.continuousOn_log.comp_continuous
            (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))
            fun q => ne_of_gt q.2.1))).prodMk continuous_const
    exact ((prodRealEquivEuclid (n + k)).symm.continuous.comp
      (c.d.ψ.continuousOn_invFun.comp_continuous hlog fun q => q.2.2)).congr fun q => by
        have hq' : 0 < q.1.2.1 0 ∧
            ((splitInteriorEquiv n k).symm (q.1.1, Real.log (q.1.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := q.2
        simp only [Function.comp_apply, Set.domRestrict_apply, dif_pos hq']; rfl

private lemma interiorBordismChart_symm_val
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (p₀ : HomotopyZeroPreimage G) (c : InteriorZeroChartData TG p₀)
    {q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)}
    (hq : q ∈ (interiorBordismChart TG p₀ c).target) :
    ((interiorBordismChart TG p₀ c).symm q).1 =
      (prodRealEquivEuclid (n + k)).symm
        (c.d.ψ.symm ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), 0)) := by
  have hq' : 0 < q.2.1 0 ∧
      ((splitInteriorEquiv n k).symm (q.1, Real.log (q.2.1 0)), (0 : EuclideanSpace ℝ (Fin k))) ∈ c.d.ψ.target := hq
  show ((interiorBordismChart TG p₀ c).invFun q).1 = _
  dsimp only [interiorBordismChart]; rw [dif_pos hq']

/-- Charted space structure on `HomotopyZeroPreimage G` modelled on `ℝ^n × [0, ∞)`. -/
@[instance_reducible]
private def chartedSpaceHomotopyZeroPreimage
    {h₀ h₁ : BallSupportedMO (n + k) k N}
    {T₀ : TransverseZeroData h₀.toContinuousMap Set.univ}
    {T₁ : TransverseZeroData h₁.toContinuousMap Set.univ}
    (hGL : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS false t ≤ 1 → G (t, x) = h₀.toContinuousMap x)
    (hGR : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS true t ≤ 1 → G (t, x) = h₁.toContinuousMap x)
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      (HomotopyZeroPreimage G) where
  atlas :=
    {χ | (∃ x₀ c₀, χ = sideBordismChart false hGL x₀ c₀) ∨
      (∃ x₁ c₁, χ = sideBordismChart true hGR x₁ c₁) ∨
      (∃ p₀ c, χ = interiorBordismChart TG p₀ c)}
  chartAt p :=
    if hp0 : p.1.1 = 0 then
      let x₀ : ZeroPreimage h₀ := ⟨p.1.2, by
        have hpe : p.1 = (0, p.1.2) := Prod.ext hp0 rfl
        rw [← hGL 0 p.1.2 ⟨le_rfl, zero_le_one⟩ (by simp [collarS]), ← hpe]; exact p.2.2⟩
      sideBordismChart false hGL x₀ (Classical.choice (exists_zeroPreimageChartData h₀ T₀ x₀))
    else if hp1 : p.1.1 = 1 then
      let x₁ : ZeroPreimage h₁ := ⟨p.1.2, by
        have hpe : p.1 = (1, p.1.2) := Prod.ext hp1 rfl
        rw [← hGR 1 p.1.2 ⟨zero_le_one, le_rfl⟩ (by simp [collarS]), ← hpe]; exact p.2.2⟩
      sideBordismChart true hGR x₁ (Classical.choice (exists_zeroPreimageChartData h₁ T₁ x₁))
    else
      interiorBordismChart TG p (Classical.choice (exists_interiorZeroChartData TG p
        ⟨lt_of_le_of_ne p.2.1.1 (Ne.symm hp0), lt_of_le_of_ne p.2.1.2 hp1⟩))
  mem_chart_source p := by
    by_cases hp0 : p.1.1 = 0
    · rw [dif_pos hp0]; exact ⟨by simp [collarS, hp0], (Classical.choice (exists_zeroPreimageChartData h₀ T₀ _)).d.mem_source⟩
    · rw [dif_neg hp0]; by_cases hp1 : p.1.1 = 1
      · rw [dif_pos hp1]; exact ⟨by simp [collarS, hp1], (Classical.choice (exists_zeroPreimageChartData h₁ T₁ _)).d.mem_source⟩
      · rw [dif_neg hp1]; exact (Classical.choice (exists_interiorZeroChartData TG p
          ⟨lt_of_le_of_ne p.2.1.1 (Ne.symm hp0), lt_of_le_of_ne p.2.1.2 hp1⟩)).d.mem_source
  chart_mem_atlas p := by
    by_cases hp0 : p.1.1 = 0
    · rw [dif_pos hp0]; exact Or.inl ⟨_, _, rfl⟩
    · rw [dif_neg hp0]; by_cases hp1 : p.1.1 = 1
      · rw [dif_pos hp1]; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · rw [dif_neg hp1]; exact Or.inr (Or.inr ⟨_, _, rfl⟩)

/-- **Uniform smoothness of all 9 transition combinations** on `HomotopyZeroPreimage G`: every chart
has a global `C^∞` ambient forward map and a `C^∞` inverse formula into `ℝ × ℝ^{n+k}`. -/
private theorem isManifold_homotopyZeroPreimage
    {h₀ h₁ : BallSupportedMO (n + k) k N}
    {T₀ : TransverseZeroData h₀.toContinuousMap Set.univ}
    {T₁ : TransverseZeroData h₁.toContinuousMap Set.univ}
    (hGL : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS false t ≤ 1 → G (t, x) = h₀.toContinuousMap x)
    (hGR : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS true t ≤ 1 → G (t, x) = h₁.toContinuousMap x)
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    letI := chartedSpaceHomotopyZeroPreimage (T₀ := T₀) (T₁ := T₁) hGL hGR TG
    IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ (HomotopyZeroPreimage G) := by
  let _ := chartedSpaceHomotopyZeroPreimage (T₀ := T₀) (T₁ := T₁) hGL hGR TG
  have hSideFwd : ∀ (b : Bool) {h_s : BallSupportedMO (n + k) k N} {T_s : TransverseZeroData h_s.toContinuousMap Set.univ}
      (hGs : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS b t ≤ 1 → G (t, x) = h_s.toContinuousMap x)
      (x₀ : ZeroPreimage h_s) (c₀ : ZeroPreimageChartData h_s T_s x₀),
      ∃ Φ : ℝ × EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
        ContDiff ℝ ∞ Φ ∧ ∀ p ∈ (sideBordismChart b hGs x₀ c₀).source,
          ((𝓡 n).prod (𝓡∂ 1)) (sideBordismChart b hGs x₀ c₀ p) = Φ p.1 := fun b _ _ hGs x₀ c₀ =>
    ⟨fun q => (euclidAddSubEquiv n k (c₀.d.π q.2), (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => collarS b q.1),
      ((euclidAddSubEquiv n k).contDiff.comp (c₀.d.π.contDiff.comp contDiff_snd)).prodMk
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ => (contDiff_collarS b).comp contDiff_fst)),
      fun p hp => Prod.ext (congrArg (euclidAddSubEquiv n k) (congrArg Prod.fst (c₀.d.eq_pair p.1.2 hp.2)))
        (by ext i; rw [Subsingleton.elim i 0]; rfl)⟩
  have hSideInv : ∀ (b : Bool) {h_s : BallSupportedMO (n + k) k N} {T_s : TransverseZeroData h_s.toContinuousMap Set.univ}
      (hGs : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS b t ≤ 1 → G (t, x) = h_s.toContinuousMap x)
      (x₀ : ZeroPreimage h_s) (c₀ : ZeroPreimageChartData h_s T_s x₀),
      ∃ (O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)))
        (Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin (n + k))),
        ContDiffOn ℝ ∞ Ψ O ∧
        ((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' (sideBordismChart b hGs x₀ c₀).target ∩ range ((𝓡 n).prod (𝓡∂ 1)) ⊆ O ∧
        ∀ w ∈ ((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' (sideBordismChart b hGs x₀ c₀).target ∩ range ((𝓡 n).prod (𝓡∂ 1)),
          ((sideBordismChart b hGs x₀ c₀).symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1 = Ψ w := fun b _ _ hGs x₀ c₀ =>
    ⟨(zeroPreimageChart x₀ c₀).target ×ˢ Set.univ,
      fun w => (collarT b (w.2 0), c₀.d.ψ.symm ((euclidAddSubEquiv n k).symm w.1, 0)),
      ((contDiff_collarT b).comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).contDiffOn.prodMk
        (c₀.d.contDiffOn_symm.comp
          ((((euclidAddSubEquiv n k).symm.contDiff.comp contDiff_fst).prodMk contDiff_const).contDiffOn) fun _ hw => hw.1),
      fun _ hw => ⟨hw.1.1, mem_univ _⟩,
      fun w hw => by
        rw [sideBordismChart_symm_val b hGs x₀ c₀ hw.1]
        exact Prod.ext (by rw [prodHalf_symm_snd_zero hw.2]) (zeroPreimageChart_symm_val x₀ c₀ hw.1.1)⟩
  have hFwd : ∀ χ ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      (HomotopyZeroPreimage G),
      ∃ Φ : ℝ × EuclideanSpace ℝ (Fin (n + k)) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
        ContDiff ℝ ∞ Φ ∧ ∀ p ∈ χ.source, ((𝓡 n).prod (𝓡∂ 1)) (χ p) = Φ p.1 := by
    rintro χ (⟨x₀, c₀, rfl⟩ | ⟨x₁, c₁, rfl⟩ | ⟨p₀, c, rfl⟩)
    · exact hSideFwd false hGL x₀ c₀
    · exact hSideFwd true hGR x₁ c₁
    · refine ⟨fun q =>
        let v := splitInteriorEquiv n k (c.d.π (prodRealEquivEuclid (n + k) q))
        (v.1, (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => Real.exp v.2), ?_, fun p hp => ?_⟩
      · have hv : ContDiff ℝ ∞ (fun q => splitInteriorEquiv n k (c.d.π (prodRealEquivEuclid (n + k) q))) :=
          (splitInteriorEquiv n k).contDiff.comp (c.d.π.contDiff.comp (prodRealEquivEuclid (n + k)).contDiff)
        exact (contDiff_fst.comp hv).prodMk
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
            (contDiff_pi.mpr fun _ => Real.contDiff_exp.comp (contDiff_snd.comp hv)))
      · have h1 := congrArg Prod.fst (c.d.eq_pair (prodRealEquivEuclid (n + k) p.1) hp)
        dsimp only at h1
        refine Prod.ext (by change (splitInteriorEquiv n k (c.d.ψ _).1).1 = _; rw [h1]) ?_
        ext i; rw [Subsingleton.elim i 0]
        change Real.exp (splitInteriorEquiv n k (c.d.ψ _).1).2 =
          Real.exp (splitInteriorEquiv n k (c.d.π (prodRealEquivEuclid (n + k) p.1))).2
        rw [h1]
  have hInv : ∀ χ ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      (HomotopyZeroPreimage G),
      ∃ (O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)))
        (Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin (n + k))),
        ContDiffOn ℝ ∞ Ψ O ∧
        ((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' χ.target ∩ range ((𝓡 n).prod (𝓡∂ 1)) ⊆ O ∧
        ∀ w ∈ ((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' χ.target ∩ range ((𝓡 n).prod (𝓡∂ 1)),
          (χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1 = Ψ w := by
    rintro χ (⟨x₀, c₀, rfl⟩ | ⟨x₁, c₁, rfl⟩ | ⟨p₀, c, rfl⟩)
    · exact hSideInv false hGL x₀ c₀
    · exact hSideInv true hGR x₁ c₁
    · let O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :=
        {w | 0 < w.2 0 ∧ ((splitInteriorEquiv n k).symm (w.1, Real.log (w.2 0)), 0) ∈ c.d.ψ.target}
      refine ⟨O, fun w => (prodRealEquivEuclid (n + k)).symm
          (c.d.ψ.symm ((splitInteriorEquiv n k).symm (w.1, Real.log (w.2 0)), 0)), ?_,
        fun w hw => ?_, fun w hw => ?_⟩
      · have hlog : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
            Real.log (w.2 0)) O := fun w hw =>
          ((Real.contDiffAt_log.mpr (ne_of_gt hw.1)).comp w
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
        exact (prodRealEquivEuclid (n + k)).symm.contDiff.comp_contDiffOn
          (c.d.contDiffOn_symm.comp
            (((splitInteriorEquiv n k).symm.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hlog)).prodMk
              contDiffOn_const) fun _ hw => hw.2)
      · have hq := hw.1
        change 0 < (((𝓡 n).prod (𝓡∂ 1)).symm w).2.1 0 ∧ _ at hq
        rwa [prodHalf_symm_snd_zero hw.2, prodHalf_symm_fst] at hq
      · rw [interiorBordismChart_symm_val TG p₀ c hw.1, prodHalf_symm_snd_zero hw.2, prodHalf_symm_fst]
  refine isManifold_of_contDiffOn ((𝓡 n).prod (𝓡∂ 1)) ∞ (HomotopyZeroPreimage G) ?_
  intro χ₁ χ₂ h₁ h₂
  obtain ⟨O, Ψ, hΨ_cd, hO_sub, hΨ_eq⟩ := hInv χ₁ h₁
  obtain ⟨Φ, hΦ_cd, hΦ_eq⟩ := hFwd χ₂ h₂
  refine (hΦ_cd.comp_contDiffOn hΨ_cd).congr_mono ?_ (fun w hw => hO_sub ⟨hw.1.1, hw.2⟩)
  intro w hw
  have h2_mem : χ₁.symm (((𝓡 n).prod (𝓡∂ 1)).symm w) ∈ χ₂.source := hw.1.2
  change ((𝓡 n).prod (𝓡∂ 1)) (χ₂ (χ₁.symm (((𝓡 n).prod (𝓡∂ 1)).symm w))) = Φ (Ψ w)
  rw [hΦ_eq _ h2_mem, hΨ_eq w ⟨hw.1.1, hw.2⟩]

/-- Unified smooth boundary collar for the left (`b = false`) or right (`b = true`) end of `HomotopyZeroPreimage G`. -/
private def sideBordismCollar (b : Bool)
    {h_s : BallSupportedMO (n + k) k N}
    {T_s : TransverseZeroData h_s.toContinuousMap Set.univ}
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (HomotopyZeroPreimage G)]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ (HomotopyZeroPreimage G)]
    (hGs : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS b t ≤ 1 → G (t, x) = h_s.toContinuousMap x)
    (hatlas : ∀ (x₀ : ZeroPreimage h_s) (c₀ : ZeroPreimageChartData h_s T_s x₀),
      sideBordismChart b hGs x₀ c₀ ∈ atlas _ (HomotopyZeroPreimage G)) :
    letI := chartedSpaceZeroPreimage h_s T_s
    BoundaryCollar (𝓡 n) ∞ (ZeroPreimage h_s) (HomotopyZeroPreimage G) := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroPreimage h_s) := chartedSpaceZeroPreimage h_s T_s
  haveI : IsManifold (𝓡 n) ∞ (ZeroPreimage h_s) := isManifold_zeroPreimage h_s T_s
  let sideTarget : Opens (HomotopyZeroPreimage G) :=
    ⟨{p | collarS b p.1.1 < 1},
      isOpen_lt ((contDiff_collarS b).continuous.comp (continuous_fst.comp continuous_subtype_val)) continuous_const⟩
  let eEquiv : collarOpen (ZeroPreimage h_s) ≃ sideTarget :=
    { toFun := fun ⟨⟨x, s⟩, hs⟩ =>
        ⟨⟨(collarT b (s.1 0), x.1), collarT_mem_Icc b s.2 hs,
          by rw [hGs _ _ (collarT_mem_Icc b s.2 hs) (by rw [collarS_collarT]; exact le_of_lt hs)]; exact x.2⟩,
          by change collarS b (collarT b (s.1 0)) < 1; rw [collarS_collarT]; exact hs⟩
      invFun := fun ⟨p, hp⟩ =>
        ⟨(⟨p.1.2, by rw [← hGs p.1.1 p.1.2 p.2.1 (le_of_lt hp)]; exact p.2.2⟩,
          mkHalf (collarS b p.1.1) (collarS_nonneg b p.2.1)), hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by
        ext1; exact Prod.ext (Subtype.ext rfl) (by ext i; rw [Subsingleton.elim i 0]; exact collarS_collarT b _)
      right_inv := fun ⟨p, _⟩ => by ext1; apply Subtype.ext; exact Prod.ext (collarT_collarS b p.1.1) rfl }
  refine { targetOpen := sideTarget, toDiffeomorph := { toEquiv := eEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ } }
  · rw [BoundaryCollar.contMDiff_opens_iff]
    intro ⟨⟨x₀, s₀⟩, (hs₀ : s₀.1 0 < 1)⟩
    let c₀ := Classical.choice (exists_zeroPreimageChartData h_s T_s x₀)
    let χ := sideBordismChart b hGs x₀ c₀
    let p₀ : HomotopyZeroPreimage G := ⟨(collarT b (s₀.1 0), x₀.1), collarT_mem_Icc b s₀.2 hs₀,
      by rw [hGs _ _ (collarT_mem_Icc b s₀.2 hs₀) (by rw [collarS_collarT]; exact le_of_lt hs₀)]; exact x₀.2⟩
    let extF : ZeroPreimage h_s × EuclideanHalfSpace 1 → HomotopyZeroPreimage G := fun q =>
      if hq : q.2.1 0 < 1 then ⟨(collarT b (q.2.1 0), q.1.1), collarT_mem_Icc b q.2.2 hq,
        by rw [hGs _ _ (collarT_mem_Icc b q.2.2 hq) (by rw [collarS_collarT]; exact le_of_lt hq)]; exact q.1.2⟩
      else p₀
    have h1 : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ extF (x₀, s₀) := by
      have hχ := IsManifold.subset_maximalAtlas (I := (𝓡 n).prod (𝓡∂ 1)) (n := ∞) (hatlas x₀ c₀)
      have hsrc : extF (x₀, s₀) ∈ χ.source := by
        simp only [extF, dif_pos hs₀]; exact ⟨by rw [collarS_collarT]; exact hs₀, c₀.d.mem_source⟩
      refine (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        hχ (mem_chart_source _ _) hsrc).mpr ⟨?_, ?_⟩
      · have hcont : ContinuousOn extF (collarDomain (ZeroPreimage h_s)) := by
          refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
          exact (((contDiff_collarT b).continuous.comp
            (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).congr fun q => by
              have hq : q.1.2.1 0 < 1 := q.2; simp only [Function.comp_apply, Set.domRestrict_apply, extF, dif_pos hq]
        exact hcont.continuousAt ((isOpen_collarDomain _).mem_nhds hs₀)
      · have hopen : IsOpen ((zeroPreimageChart x₀ c₀).target ×ˢ {v : EuclideanSpace ℝ (Fin 1) | v 0 < 1}) :=
          (zeroPreimageChart x₀ c₀).open_target.prod
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
        have hmem : ((𝓡 n).prod (𝓡∂ 1)) (chartAt _ (x₀, s₀) (x₀, s₀)) ∈
            (zeroPreimageChart x₀ c₀).target ×ˢ {v : EuclideanSpace ℝ (Fin 1) | v 0 < 1} :=
          ⟨(zeroPreimageChart x₀ c₀).map_source c₀.d.mem_source, hs₀⟩
        refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ (mem_chart_source _ _),
            id_eq, extF, dif_pos hs₀]
          exact Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; exact collarS_collarT b _))
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with w hw hwr
        have hq2 : (((𝓡 n).prod (𝓡∂ 1)).symm w).2.1 0 < 1 := by rw [prodHalf_symm_snd_zero hwr]; exact hw.2
        change ((𝓡 n).prod (𝓡∂ 1)) (χ (extF ((zeroPreimageChart x₀ c₀).symm w.1,
          (((𝓡 n).prod (𝓡∂ 1)).symm w).2))) = w
        simp only [extF, dif_pos hq2]
        exact Prod.ext ((zeroPreimageChart x₀ c₀).right_inv hw.1) (by
          ext i; rw [Subsingleton.elim i 0]
          change collarS b (collarT b ((((𝓡 n).prod (𝓡∂ 1)).symm w).2.1 0)) = w.2 0
          rw [collarS_collarT, prodHalf_symm_snd_zero hwr])
    exact ((contMDiffAt_subtype_iff (U := collarOpen (ZeroPreimage h_s))
      (x := ⟨(x₀, s₀), hs₀⟩)).mpr h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨⟨_, s⟩, hs⟩ => by
        have hs' : s.1 0 < 1 := hs
        apply Subtype.ext; dsimp only [Function.comp_apply, eEquiv, extF]; rw [dif_pos hs']; rfl)
  · rw [BoundaryCollar.contMDiff_opens_iff]
    intro ⟨p₀, (hp₀ : collarS b p₀.1.1 < 1)⟩
    let x₀ : ZeroPreimage h_s := ⟨p₀.1.2, by rw [← hGs p₀.1.1 p₀.1.2 p₀.2.1 (le_of_lt hp₀)]; exact p₀.2.2⟩
    let c₀ := Classical.choice (exists_zeroPreimageChartData h_s T_s x₀)
    let χ := sideBordismChart b hGs x₀ c₀
    let s₀ : EuclideanHalfSpace 1 := mkHalf (collarS b p₀.1.1) (collarS_nonneg b p₀.2.1)
    let extG : HomotopyZeroPreimage G → ZeroPreimage h_s × EuclideanHalfSpace 1 := fun p =>
      if hp : collarS b p.1.1 < 1 then
        (⟨p.1.2, by rw [← hGs p.1.1 p.1.2 p.2.1 (le_of_lt hp)]; exact p.2.2⟩,
          mkHalf (collarS b p.1.1) (collarS_nonneg b p.2.1))
      else (x₀, s₀)
    have hext0 : extG p₀ = (x₀, s₀) := by dsimp only [extG]; rw [dif_pos hp₀]
    have h1 : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ extG p₀ := by
      have hχ := IsManifold.subset_maximalAtlas (I := (𝓡 n).prod (𝓡∂ 1)) (n := ∞) (hatlas x₀ c₀)
      have hsrc : p₀ ∈ χ.source := ⟨hp₀, c₀.d.mem_source⟩
      have htgt : extG p₀ ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
          (x₀, s₀)).source := by rw [hext0]; exact ⟨c₀.d.mem_source, mem_univ _⟩
      refine (contMDiffAt_iff_of_mem_maximalAtlas hχ
        (IsManifold.chart_mem_maximalAtlas _) hsrc htgt).mpr ⟨?_, ?_⟩
      · have hcont : ContinuousOn extG sideTarget := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have hc1 : Continuous (fun q : sideTarget =>
              (⟨q.1.1.2, by rw [← hGs q.1.1.1 q.1.1.2 q.1.2.1 (le_of_lt q.2)]; exact q.1.2.2⟩ : ZeroPreimage h_s)) :=
            continuous_induced_rng.mpr (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
          have hc2 : Continuous (fun q : sideTarget => mkHalfClamped (collarS b q.1.1.1)) :=
            continuous_mkHalfClamped.comp ((contDiff_collarS b).continuous.comp
              (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
          exact (hc1.prodMk hc2).congr fun q => by
            have hq : collarS b q.1.1.1 < 1 := q.2
            simp only [Set.domRestrict_apply, extG, dif_pos hq]
            exact Prod.ext rfl (mkHalfClamped_eq_mkHalf (collarS_nonneg b q.1.2.1))
        exact hcont.continuousAt (sideTarget.isOpen.mem_nhds hp₀)
      · have hopen : IsOpen ((zeroPreimageChart x₀ c₀).target ×ˢ {v : EuclideanSpace ℝ (Fin 1) | v 0 < 1}) :=
          (zeroPreimageChart x₀ c₀).open_target.prod
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
        have hmem : ((𝓡 n).prod (𝓡∂ 1)) (χ p₀) ∈
            (zeroPreimageChart x₀ c₀).target ×ˢ {v : EuclideanSpace ℝ (Fin 1) | v 0 < 1} :=
          ⟨(zeroPreimageChart x₀ c₀).map_source (x := x₀) c₀.d.mem_source, hp₀⟩
        refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
          rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hsrc, hext0]
          rfl)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with w hw hwr
        have hq : (((𝓡 n).prod (𝓡∂ 1)).symm w) ∈ χ.target :=
          ⟨hw.1, by change (((𝓡 n).prod (𝓡∂ 1)).symm w).2.1 0 < 1; rw [prodHalf_symm_snd_zero hwr]; exact hw.2⟩
        have hp_lt : collarS b (χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1.1 < 1 := (χ.map_target hq).1
        have hsymm := sideBordismChart_symm_val b hGs x₀ c₀ hq
        change ((𝓡 n).prod (𝓡∂ 1)) (chartAt _ (x₀, s₀) (extG (χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)))) = w
        dsimp only [extG]; rw [dif_pos hp_lt]
        have hfst_eq : (⟨(χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1.2,
            by rw [← hGs _ _ (χ.symm _).2.1 (le_of_lt hp_lt)]; exact (χ.symm _).2.2⟩ : ZeroPreimage h_s) =
            (zeroPreimageChart x₀ c₀).symm w.1 := Subtype.ext (congrArg Prod.snd hsymm)
        have hsnd_eq : (χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1.1 = collarT b (w.2 0) :=
          (congrArg Prod.fst hsymm).trans (by rw [prodHalf_symm_snd_zero hwr])
        refine Prod.ext ?_ (by
          ext i; rw [Subsingleton.elim i 0]
          change collarS b (χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1.1 = w.2 0
          rw [hsnd_eq, collarS_collarT])
        change (zeroPreimageChart x₀ c₀) ⟨(χ.symm (((𝓡 n).prod (𝓡∂ 1)).symm w)).1.2, _⟩ = w.1
        rw [hfst_eq, (zeroPreimageChart x₀ c₀).right_inv hw.1]
    exact ((contMDiffAt_subtype_iff (U := sideTarget) (x := ⟨p₀, hp₀⟩)).mpr h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨p, hp⟩ => by
        have hp' : collarS b p.1.1 < 1 := hp
        dsimp only [Function.comp_apply, eEquiv, extG]; rw [dif_pos hp']; rfl)

/-- **Collared `SmoothBordism` from a collared transverse homotopy** `G : ℝ × ℝ^{n+k} → MO(k, N)`. -/
def transverseHomotopyBordism
    {h₀ h₁ : BallSupportedMO (n + k) k N}
    {T₀ : TransverseZeroData h₀.toContinuousMap Set.univ}
    {T₁ : TransverseZeroData h₁.toContinuousMap Set.univ} {R : ℝ}
    (hGL : ∀ t x, t ≤ 1 / 16 → G (t, x) = h₀.toContinuousMap x)
    (hGR : ∀ t x, 15 / 16 ≤ t → G (t, x) = h₁.toContinuousMap x)
    (hGRball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R → G (t, x) = moBase k N)
    (TG : TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    SmoothBordism (zeroPreimageManifold h₀ T₀) (zeroPreimageManifold h₁ T₁) := by
  have hGL' : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS false t ≤ 1 → G (t, x) = h₀.toContinuousMap x :=
    fun t x _ ht => hGL t x (by simp [collarS] at ht; linarith)
  have hGR' : ∀ t x, t ∈ Set.Icc (0 : ℝ) 1 → collarS true t ≤ 1 → G (t, x) = h₁.toContinuousMap x :=
    fun t x _ ht => hGR t x (by simp [collarS] at ht; linarith)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroPreimage h₀) := chartedSpaceZeroPreimage h₀ T₀
  haveI : IsManifold (𝓡 n) ∞ (ZeroPreimage h₀) := isManifold_zeroPreimage h₀ T₀
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroPreimage h₁) := chartedSpaceZeroPreimage h₁ T₁
  haveI : IsManifold (𝓡 n) ∞ (ZeroPreimage h₁) := isManifold_zeroPreimage h₁ T₁
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      (HomotopyZeroPreimage G) := chartedSpaceHomotopyZeroPreimage (T₀ := T₀) (T₁ := T₁) hGL' hGR' TG
  haveI : IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ (HomotopyZeroPreimage G) :=
    isManifold_homotopyZeroPreimage (T₀ := T₀) (T₁ := T₁) hGL' hGR' TG
  haveI : CompactSpace (HomotopyZeroPreimage G) := compactSpace_homotopyZeroPreimage hGRball
  let leftCollar := sideBordismCollar false (T_s := T₀) hGL' fun x₀ c₀ => Or.inl ⟨x₀, c₀, rfl⟩
  let rightCollar := sideBordismCollar true (T_s := T₁) hGR' fun x₁ c₁ => Or.inr (Or.inl ⟨x₁, c₁, rfl⟩)
  refine
    { W := HomotopyZeroPreimage G, F := fun _ => PUnit.unit, hF := continuous_const,
      leftCollar := leftCollar, rightCollar := rightCollar,
      disjoint_collars := Set.disjoint_left.mpr fun p h1 h2 => by
        have h1' : 16 * p.1.1 < 1 := h1; have h2' : 16 * (1 - p.1.1) < 1 := h2; linarith,
      boundary_eq := ?_, left_compat := fun _ => rfl, right_compat := fun _ => rfl }
  ext p; constructor
  · intro hp
    by_cases hp0 : p.1.1 = 0
    · left
      have hpe : p.1 = (0, p.1.2) := Prod.ext hp0 rfl
      refine ⟨⟨p.1.2, by rw [← hGL 0 p.1.2 (by norm_num), ← hpe]; exact p.2.2⟩, ?_⟩
      apply Subtype.ext; exact Prod.ext (by change collarT false 0 = p.1.1; simp [collarT, hp0]) rfl
    · by_cases hp1 : p.1.1 = 1
      · right
        have hpe : p.1 = (1, p.1.2) := Prod.ext hp1 rfl
        refine ⟨⟨p.1.2, by rw [← hGR 1 p.1.2 (by norm_num), ← hpe]; exact p.2.2⟩, ?_⟩
        apply Subtype.ext; exact Prod.ext (by change collarT true 0 = p.1.1; simp [collarT, hp1]) rfl
      · exfalso
        have hint : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint p := by
          rw [ModelWithCorners.IsInteriorPoint]
          change ((𝓡 n).prod (𝓡∂ 1)) (chartAt _ p p) ∈ interior (range ((𝓡 n).prod (𝓡∂ 1)))
          have hrng : range ((𝓡 n).prod (𝓡∂ 1)) = (univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ range (𝓡∂ 1) := by
            ext ⟨u, v⟩; refine ⟨fun ⟨⟨_, b⟩, h⟩ => ⟨mem_univ _, b, congrArg Prod.snd h⟩,
              fun ⟨_, b, h⟩ => ⟨(u, b), Prod.ext rfl h⟩⟩
          rw [hrng, interior_prod_eq, interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
          refine ⟨mem_univ _, ?_⟩
          have hch : chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p =
              interiorBordismChart TG p (Classical.choice (exists_interiorZeroChartData TG p
                ⟨lt_of_le_of_ne p.2.1.1 (Ne.symm hp0), lt_of_le_of_ne p.2.1.2 hp1⟩)) := by
            show (if hp0' : p.1.1 = 0 then _ else if hp1' : p.1.1 = 1 then _ else _) = _
            rw [dif_neg hp0, dif_neg hp1]
          change 0 < (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p p).2.1 0
          rw [hch]; exact Real.exp_pos _
        exact Set.disjoint_left.mp ((𝓡 n).prod (𝓡∂ 1)).disjoint_interior_boundary hint hp
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact leftCollar.bdy_mem_boundary (by simp) x
    · exact rightCollar.bdy_mem_boundary (by simp) x

end HomotopyBordism

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
