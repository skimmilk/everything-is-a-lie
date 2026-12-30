/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.DriverPushforward
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldSummary

/-!
# Edge-Variable 2D `U(N)`/`SU(N)` Yang–Mills Theory and Driver's Reduction Theorem

Builds on `DriverPushforward` to define the genuine edge-variable 2D Yang–Mills theory on any
`PlanarGraph V E F` (one group variable per edge `U : Fin E → U(N)` or `SU(N)`, weighted
exclusively by the product of bounded-face heat kernels with no weight on the unbounded exterior
face) and proves:

1. **Bounded Face-Lasso Generation (`edgePathHol_rootLasso_eq_wordEval_lassoMap`):**
   for every closed edge walk `γ`, its root-anchored lasso holonomy equals
   `wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)`.
2. **Exact Gauge Invariance (`uNPlanarExpect_gaugeAct`, `suNPlanarExpect_gaugeAct`):**
   both the bounded-face heat-kernel density and every closed-loop Wilson trace are invariant
   under arbitrary vertex gauge transformations `h : Fin V → G`.
3. **Automatic Unit Partition Function (`uNPlanarPartition_eq_one`, `suNPlanarPartition_eq_one`):**
   for every `PlanarGraph V E F`, `Z = 1` for both `U(N)` (`N ≥ 1`) and `SU(N)` (`N ≥ 2`).
4. **Driver's Exact Reduction Theorem (`uNPlanarLoopExpect_eq_uNMultiWordExpect`,
   `suNPlanarLoopExpect_eq_suNMultiWordExpect`):**
   for any finite list of closed edge walks `γs` on `Γ`, the edge-variable 2D Yang–Mills
   expectation equals `uNMultiWordExpect` (resp. `suNMultiWordExpect`) evaluated on
   `configOfList (γs.map Γ.loopToFaceWord)` with face areas `Γ.area`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open scoped BigOperators ENNReal Matrix
open MeasureTheory
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.AbelianContinuum SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.LatticeGauge.SUND4

noncomputable section

/-! ### 1. Face-Lasso Generation and Edge-Variable Loop Observables -/

/-- **Bounded Face-Lasso Generation:** for any closed edge walk `γ` based at `v₀`, the holonomy
of the root-anchored lasso `treePath v₀ ++ γ ++ walkInv (treePath v₀)` equals the explicit face
word `wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)`. -/
theorem edgePathHol_rootLasso_eq_wordEval_lassoMap {G : Type*} [Group G] {V E F : ℕ}
    (Γ : PlanarGraph V E F) (U : Fin E → G) {v₀ : Fin V} {γ : List (Fin E × Bool)}
    (hγ : IsClosedWalk Γ.src Γ.tgt v₀ γ) :
    edgePathHol U (Γ.treePath v₀ ++ γ ++ walkInv (Γ.treePath v₀)) =
      wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ) := by
  rw [edgePathHol_append, edgePathHol_append, edgePathHol_walkInv,
    Γ.edgePathHol_closed_eq_conj_wordEval_lassoMap U hγ]
  unfold PlanarGraph.treeGauge; group

/-- Replacing face areas via `withAreas` leaves `nonTreeToFaceWord` unchanged. -/
lemma PlanarGraph.nonTreeToFaceWord_withAreas {V E F : ℕ} (Γ : PlanarGraph V E F)
    (A : Fin F → ℝ) (hA : ∀ f : Fin F, 0 < A f) :
    ∀ f : Fin F, (Γ.withAreas A hA).nonTreeToFaceWord f = Γ.nonTreeToFaceWord f := by
  have haux : ∀ (k : ℕ) (f : Fin F), f.1 = k →
      (Γ.withAreas A hA).nonTreeToFaceWord f = Γ.nonTreeToFaceWord f := fun k =>
    Nat.strongRecOn k fun n ih f hfk => by
      have hexp : ∀ (L : List (Fin F × Bool)), (∀ s ∈ L, s.1 < f) →
          (Γ.withAreas A hA).expandNonTreeWord L = Γ.expandNonTreeWord L := by
        intro L hL; induction L with
        | nil => rfl
        | cons s L ihL =>
          rw [PlanarGraph.expandNonTreeWord_cons, PlanarGraph.expandNonTreeWord_cons,
            ihL fun t ht => hL t (List.mem_cons_of_mem _ ht),
            ih s.1.1 (hfk ▸ hL s List.mem_cons_self) s.1 rfl]
      rw [PlanarGraph.nonTreeToFaceWord_eq, PlanarGraph.nonTreeToFaceWord_eq]
      have hsign : (Γ.withAreas A hA).faceSign f = Γ.faceSign f := rfl
      have hpre : (Γ.withAreas A hA).facePrefix f = Γ.facePrefix f := rfl
      have hsuf : (Γ.withAreas A hA).faceSuffix f = Γ.faceSuffix f := rfl
      rw [hsign, hpre, hsuf, hexp (Γ.facePrefix f) (Γ.facePrefix_lt f),
        hexp (Γ.faceSuffix f) (Γ.faceSuffix_lt f)]
  intro f; exact haux f.1 f rfl

/-- Replacing face areas via `withAreas` leaves `loopToFaceWord` unchanged. -/
lemma PlanarGraph.loopToFaceWord_withAreas {V E F : ℕ} (Γ : PlanarGraph V E F)
    (A : Fin F → ℝ) (hA : ∀ f : Fin F, 0 < A f) (γ : List (Fin E × Bool)) :
    (Γ.withAreas A hA).loopToFaceWord γ = Γ.loopToFaceWord γ := by
  unfold PlanarGraph.loopToFaceWord PlanarGraph.expandNonTreeWord
  change (extractNonTree Γ.isTreeEdge Γ.nonTreeEdge γ).flatMap _ = _
  refine List.flatMap_congr fun s _ => ?_
  rw [Γ.nonTreeToFaceWord_withAreas A hA s.1]

/-- Normalized Wilson loop trace `(1 / N) Tr(edgePathHol U γ)` on `CompactU N` edge variables. -/
def uNEdgeLoopTrace (N : ℕ) {E : ℕ} (γ : List (Fin E × Bool)) (U : Fin E → CompactU N) : ℂ :=
  (1 / (N : ℂ)) * (edgePathHol U γ).1.trace

/-- Multi-loop product `∏_j (1 / N) Tr(edgePathHol U γ_j)` on `CompactU N` edge variables. -/
def uNEdgeMultiLoop (N : ℕ) {E : ℕ} (γs : List (List (Fin E × Bool))) (U : Fin E → CompactU N) : ℂ :=
  (γs.map fun γ => uNEdgeLoopTrace N γ U).prod

/-- Normalized Wilson loop trace `(1 / N) Tr(edgePathHol U γ)` on `CompactSU N` edge variables. -/
def suNEdgeLoopTrace (N : ℕ) {E : ℕ} (γ : List (Fin E × Bool)) (U : Fin E → CompactSU N) : ℂ :=
  (1 / (N : ℂ)) * (edgePathHol U γ).1.trace

/-- Multi-loop product `∏_j (1 / N) Tr(edgePathHol U γ_j)` on `CompactSU N` edge variables. -/
def suNEdgeMultiLoop (N : ℕ) {E : ℕ} (γs : List (List (Fin E × Bool))) (U : Fin E → CompactSU N) : ℂ :=
  (γs.map fun γ => suNEdgeLoopTrace N γ U).prod

private lemma trace_conj_uN {N : ℕ} (g X : CompactU N) : (g * X * g⁻¹).1.trace = X.1.trace := by
  change (g.1 * X.1 * (g⁻¹).1).trace = X.1.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [h1, Matrix.one_mul]

private lemma trace_conj_suN {N : ℕ} (g X : CompactSU N) : (g * X * g⁻¹).1.trace = X.1.trace := by
  change (g.1 * X.1 * (g⁻¹).1).trace = X.1.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [h1, Matrix.one_mul]

lemma continuous_uNEdgeLoopTrace {N E : ℕ} (γ : List (Fin E × Bool)) :
    Continuous (uNEdgeLoopTrace N γ) := by
  have hval : Continuous (fun U : Fin E → CompactU N => (edgePathHol U γ).1) :=
    continuous_subtype_val.comp (continuous_edgePathHol γ)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hval))

lemma continuous_suNEdgeLoopTrace {N E : ℕ} (γ : List (Fin E × Bool)) :
    Continuous (suNEdgeLoopTrace N γ) := by
  have hval : Continuous (fun U : Fin E → CompactSU N => (edgePathHol U γ).1) :=
    continuous_subtype_val.comp (continuous_edgePathHol γ)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hval))

lemma continuous_uNEdgeMultiLoop {N E : ℕ} (γs : List (List (Fin E × Bool))) :
    Continuous (uNEdgeMultiLoop N γs) := by
  induction γs with
  | nil => exact continuous_const
  | cons γ γs ih => exact (continuous_uNEdgeLoopTrace γ).mul ih

lemma continuous_suNEdgeMultiLoop {N E : ℕ} (γs : List (List (Fin E × Bool))) :
    Continuous (suNEdgeMultiLoop N γs) := by
  induction γs with
  | nil => exact continuous_const
  | cons γ γs ih => exact (continuous_suNEdgeLoopTrace γ).mul ih

/-- Gauge invariance of any closed edge-loop trace on `CompactU N`. -/
lemma uNEdgeLoopTrace_gaugeAct {N V E : ℕ} {src tgt : Fin E → Fin V}
    (h : Fin V → CompactU N) (U : Fin E → CompactU N)
    {v₀ : Fin V} {γ : List (Fin E × Bool)} (hγ : IsClosedWalk src tgt v₀ γ) :
    uNEdgeLoopTrace N γ (gaugeAct src tgt h U) = uNEdgeLoopTrace N γ U := by
  unfold uNEdgeLoopTrace
  rw [edgePathHol_gaugeAct_closed src tgt h U hγ, trace_conj_uN]

/-- Gauge invariance of any closed edge-loop trace on `CompactSU N`. -/
lemma suNEdgeLoopTrace_gaugeAct {N V E : ℕ} {src tgt : Fin E → Fin V}
    (h : Fin V → CompactSU N) (U : Fin E → CompactSU N)
    {v₀ : Fin V} {γ : List (Fin E × Bool)} (hγ : IsClosedWalk src tgt v₀ γ) :
    suNEdgeLoopTrace N γ (gaugeAct src tgt h U) = suNEdgeLoopTrace N γ U := by
  unfold suNEdgeLoopTrace
  rw [edgePathHol_gaugeAct_closed src tgt h U hγ, trace_conj_suN]

lemma uNEdgeLoopTrace_axialFromFace {N V E F : ℕ} (Γ : PlanarGraph V E F)
    (γ : List (Fin E × Bool)) (H : Fin F → CompactU N) :
    uNEdgeLoopTrace N γ (Γ.axialFromFace H) = uNWordTrace N (Γ.loopToFaceWord γ) H := by
  unfold uNEdgeLoopTrace uNWordTrace
  rw [Γ.edgePathHol_axialFromFace]

lemma suNEdgeLoopTrace_axialFromFace {N V E F : ℕ} (Γ : PlanarGraph V E F)
    (γ : List (Fin E × Bool)) (H : Fin F → CompactSU N) :
    suNEdgeLoopTrace N γ (Γ.axialFromFace H) = suNWordTrace N (Γ.loopToFaceWord γ) H := by
  unfold suNEdgeLoopTrace suNWordTrace
  rw [Γ.edgePathHol_axialFromFace]

private lemma uNMultiWord_configOfList {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    (ws : List (FaceWord r)) (H : Fin r → CompactU N) :
    uNMultiWord N (configOfList ws) H = (ws.map fun w => uNWordTrace N w H).prod := by
  unfold uNMultiWord configOfList; dsimp only
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    cases w with
    | nil =>
      have h1 : uNWordTrace N ([] : FaceWord r) H = 1 := by
        unfold uNWordTrace
        change (1 / (N : ℂ)) * (1 : Matrix (Fin N) (Fin N) ℂ).trace = 1
        rw [Matrix.trace_one, Fintype.card_fin]
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      simp [h1, ih]
    | cons a w => simp [ih]

private lemma suNMultiWord_configOfList {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    (ws : List (FaceWord r)) (H : Fin r → CompactSU N) :
    suNMultiWord N (configOfList ws) H = (ws.map fun w => suNWordTrace N w H).prod := by
  unfold suNMultiWord configOfList; dsimp only
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    cases w with
    | nil =>
      have h1 : suNWordTrace N ([] : FaceWord r) H = 1 := by
        unfold suNWordTrace
        change (1 / (N : ℂ)) * (1 : Matrix (Fin N) (Fin N) ℂ).trace = 1
        rw [Matrix.trace_one, Fintype.card_fin]
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      simp [h1, ih]
    | cons a w => simp [ih]

/-! ### 2. Edge-Variable 2D Yang–Mills Expectations, `Z = 1`, and Driver Reduction -/

/-- Bounded-face heat-kernel density on `CompactU N` edge configurations of `Γ` ('t Hooft scaled
`A_f / N`; the unbounded exterior face carries no heat-kernel weight). -/
def uNPlanarDensity (N : ℕ) {V E F : ℕ} (Γ : PlanarGraph V E F) (U : Fin E → CompactU N) : ℂ :=
  ∏ f : Fin F, uNHeatKernel N (Γ.area f / (N : ℝ)) (edgePathHol U (Γ.faceBoundary f))

/-- Edge-variable 2D `U(N)` Yang–Mills expectation on `Γ` against product Haar measure. -/
def uNPlanarExpect (N : ℕ) {V E F : ℕ} (Γ : PlanarGraph V E F)
    (Φ : (Fin E → CompactU N) → ℂ) : ℂ :=
  ∫ U : Fin E → CompactU N, uNPlanarDensity N Γ U * Φ U
    ∂(Measure.pi fun _ : Fin E => uNHaarMeasure N)

/-- Edge-variable 2D `U(N)` multi-loop Wilson expectation on `Γ`. -/
def uNPlanarLoopExpect (N : ℕ) {V E F : ℕ} (Γ : PlanarGraph V E F)
    (γs : List (List (Fin E × Bool))) : ℂ :=
  uNPlanarExpect N Γ (uNEdgeMultiLoop N γs)

/-- Bounded-face heat-kernel density on `CompactSU N` edge configurations of `Γ` (`N ≥ 2`,
't Hooft scaled `A_f / N`; no heat-kernel weight on the unbounded exterior face). -/
def suNPlanarDensity (N : ℕ) (h2 : 2 ≤ N) {V E F : ℕ} (Γ : PlanarGraph V E F)
    (U : Fin E → CompactSU N) : ℂ :=
  ∏ f : Fin F, heatKernelG (suNYM2DSystem N h2) (Γ.area f / (N : ℝ)) (edgePathHol U (Γ.faceBoundary f))

/-- Edge-variable 2D `SU(N)` Yang–Mills expectation on `Γ` against product Haar measure (`N ≥ 2`). -/
def suNPlanarExpect (N : ℕ) (h2 : 2 ≤ N) {V E F : ℕ} (Γ : PlanarGraph V E F)
    (Φ : (Fin E → CompactSU N) → ℂ) : ℂ :=
  ∫ U : Fin E → CompactSU N, suNPlanarDensity N h2 Γ U * Φ U
    ∂(Measure.pi fun _ : Fin E => suNHaarMeasure N)

/-- Edge-variable 2D `SU(N)` multi-loop Wilson expectation on `Γ` (`N ≥ 2`). -/
def suNPlanarLoopExpect (N : ℕ) (h2 : 2 ≤ N) {V E F : ℕ} (Γ : PlanarGraph V E F)
    (γs : List (List (Fin E × Bool))) : ℂ :=
  suNPlanarExpect N h2 Γ (suNEdgeMultiLoop N γs)

lemma continuous_uNPlanarDensity {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F) :
    Continuous (uNPlanarDensity N Γ) :=
  continuous_finsetProd _ fun f _ =>
    (continuous_uNHeatKernel hN (div_pos (Γ.area_pos f) (by positivity))).comp
      (continuous_edgePathHol (Γ.faceBoundary f))

lemma continuous_suNPlanarDensity {N V E F : ℕ} (h2 : 2 ≤ N) (Γ : PlanarGraph V E F) :
    Continuous (suNPlanarDensity N h2 Γ) :=
  continuous_finsetProd _ fun f _ =>
    (continuous_heatKernelG (suNYM2DSystem N h2) (div_pos (Γ.area_pos f) (by positivity))).comp
      (continuous_edgePathHol (Γ.faceBoundary f))

lemma uNPlanarDensity_gaugeAct {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F)
    (h : Fin V → CompactU N) (U : Fin E → CompactU N) :
    uNPlanarDensity N Γ (gaugeAct Γ.src Γ.tgt h U) = uNPlanarDensity N Γ U :=
  Finset.prod_congr rfl fun f _ => by
    rw [edgePathHol_gaugeAct_closed Γ.src Γ.tgt h U (Γ.faceBoundary_closed f),
      uNHeatKernel_conj hN]

lemma suNPlanarDensity_gaugeAct {N V E F : ℕ} (h2 : 2 ≤ N) (Γ : PlanarGraph V E F)
    (h : Fin V → CompactSU N) (U : Fin E → CompactSU N) :
    suNPlanarDensity N h2 Γ (gaugeAct Γ.src Γ.tgt h U) = suNPlanarDensity N h2 Γ U :=
  Finset.prod_congr rfl fun f _ => by
    rw [edgePathHol_gaugeAct_closed Γ.src Γ.tgt h U (Γ.faceBoundary_closed f),
      heatKernelG_conj]

/-- Exact gauge invariance of `uNPlanarExpect` under any vertex gauge transformation. -/
theorem uNPlanarExpect_gaugeAct {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F)
    (h : Fin V → CompactU N) {Φ : (Fin E → CompactU N) → ℂ} (hΦ : Continuous Φ) :
    uNPlanarExpect N Γ (fun U => Φ (gaugeAct Γ.src Γ.tgt h U)) = uNPlanarExpect N Γ Φ := by
  have : NeZero N := ⟨by omega⟩
  unfold uNPlanarExpect
  have hmp : MeasurePreserving (gaugeAct Γ.src Γ.tgt h)
      (Measure.pi fun _ : Fin E => uNHaarMeasure N)
      (Measure.pi fun _ : Fin E => uNHaarMeasure N) :=
    measurePreserving_pi _ _ fun e =>
      (measurePreserving_mul_right (uNHaarMeasure N) _).comp
        (measurePreserving_mul_left (uNHaarMeasure N) _)
  let Ff : (Fin E → CompactU N) → ℂ := fun U => uNPlanarDensity N Γ U * Φ U
  have hrew : (fun U : Fin E → CompactU N => uNPlanarDensity N Γ U * Φ (gaugeAct Γ.src Γ.tgt h U)) =
      fun U => Ff (gaugeAct Γ.src Γ.tgt h U) :=
    funext fun U => by simp only [Ff, uNPlanarDensity_gaugeAct hN]
  rw [hrew]
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable
    ((continuous_uNPlanarDensity hN Γ).mul hΦ).aestronglyMeasurable).symm

/-- Exact gauge invariance of `suNPlanarExpect` under any vertex gauge transformation (`N ≥ 2`). -/
theorem suNPlanarExpect_gaugeAct {N V E F : ℕ} (h2 : 2 ≤ N) (Γ : PlanarGraph V E F)
    (h : Fin V → CompactSU N) {Φ : (Fin E → CompactSU N) → ℂ} (hΦ : Continuous Φ) :
    suNPlanarExpect N h2 Γ (fun U => Φ (gaugeAct Γ.src Γ.tgt h U)) = suNPlanarExpect N h2 Γ Φ := by
  unfold suNPlanarExpect
  have hmp : MeasurePreserving (gaugeAct Γ.src Γ.tgt h)
      (Measure.pi fun _ : Fin E => suNHaarMeasure N)
      (Measure.pi fun _ : Fin E => suNHaarMeasure N) :=
    measurePreserving_pi _ _ fun e =>
      (measurePreserving_mul_right (suNHaarMeasure N) _).comp
        (measurePreserving_mul_left (suNHaarMeasure N) _)
  let Ff : (Fin E → CompactSU N) → ℂ := fun U => suNPlanarDensity N h2 Γ U * Φ U
  have hrew : (fun U : Fin E → CompactSU N => suNPlanarDensity N h2 Γ U * Φ (gaugeAct Γ.src Γ.tgt h U)) =
      fun U => Ff (gaugeAct Γ.src Γ.tgt h U) :=
    funext fun U => by simp only [Ff, suNPlanarDensity_gaugeAct h2]
  rw [hrew]
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable
    ((continuous_suNPlanarDensity h2 Γ).mul hΦ).aestronglyMeasurable).symm

/-- **Driver's Exact Gauge-Invariant Expectation Reduction (`U(N)`):**
reduces any continuous gauge-invariant edge-variable expectation on `Γ` to an integral over
independent face holonomies `H : Fin F → CompactU N`. -/
theorem uNPlanarExpect_eq_faceIntegral {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F)
    {Φ : (Fin E → CompactU N) → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_gauge : ∀ h U, Φ (gaugeAct Γ.src Γ.tgt h U) = Φ U) :
    uNPlanarExpect N Γ Φ =
      ∫ H : Fin F → CompactU N,
        (∏ f : Fin F, uNHeatKernel N (Γ.area f / (N : ℝ)) (H f)) * Φ (Γ.axialFromFace H)
        ∂(uNProductMeasure N F) := by
  have : NeZero N := ⟨by omega⟩
  unfold uNPlanarExpect uNProductMeasure
  have hred := integral_gaugeInvariant_eq_faceHolonomy Γ (uNHaarMeasure N) (measurePreserving_inv_uN N)
    (Φ := fun U => uNPlanarDensity N Γ U * Φ U)
    ((continuous_uNPlanarDensity hN Γ).mul hΦ_cont)
    (fun h U => by simp only [uNPlanarDensity_gaugeAct hN, hΦ_gauge])
  rw [hred]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  dsimp only; congr 1; unfold uNPlanarDensity
  exact Finset.prod_congr rfl fun f _ => by rw [Γ.edgePathHol_axialFromFace_faceBoundary]

/-- **Driver's Exact Gauge-Invariant Expectation Reduction (`SU(N)`, `N ≥ 2`):**
reduces any continuous gauge-invariant edge-variable expectation on `Γ` to an integral over
independent face holonomies `H : Fin F → CompactSU N`. -/
theorem suNPlanarExpect_eq_faceIntegral {N V E F : ℕ} (h2 : 2 ≤ N) (Γ : PlanarGraph V E F)
    {Φ : (Fin E → CompactSU N) → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_gauge : ∀ h U, Φ (gaugeAct Γ.src Γ.tgt h U) = Φ U) :
    suNPlanarExpect N h2 Γ Φ =
      ∫ H : Fin F → CompactSU N,
        (∏ f : Fin F, heatKernelG (suNYM2DSystem N h2) (Γ.area f / (N : ℝ)) (H f)) *
          Φ (Γ.axialFromFace H)
        ∂(suNProductMeasure N F) := by
  unfold suNPlanarExpect suNProductMeasure
  have hred := integral_gaugeInvariant_eq_faceHolonomy Γ (suNHaarMeasure N) (measurePreserving_inv_suN N)
    (Φ := fun U => suNPlanarDensity N h2 Γ U * Φ U)
    ((continuous_suNPlanarDensity h2 Γ).mul hΦ_cont)
    (fun h U => by simp only [suNPlanarDensity_gaugeAct h2, hΦ_gauge])
  rw [hred]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  have hd : suNPlanarDensity N h2 Γ (Γ.axialFromFace H) =
      ∏ f : Fin F, heatKernelG (suNYM2DSystem N h2) (Γ.area f / (N : ℝ)) (H f) :=
    Finset.prod_congr rfl fun f _ => by rw [Γ.edgePathHol_axialFromFace_faceBoundary]
  exact congrArg (· * Φ (Γ.axialFromFace H)) hd

/-- Exact unit Haar normalization of the `SU(N)` heat kernel (`N ≥ 2`, `A > 0`). -/
theorem integral_suNHeatKernel_eq_one {N : ℕ} (h2 : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) A U ∂(suNHaarMeasure N) = 1 := by
  let z0 : SUNDomPart N := 0
  have hchar : ∀ U : CompactSU N, (suNYM2DSystem N h2).char z0 U = 1 := fun U => by
    rw [show (suNYM2DSystem N h2).char z0 U = suNSchurClassFn N h2 z0.val U from
      (suNSchurClassFn_eq_irrep_char h2 z0.val (z0.dom h2) U).symm,
      SUNDomPart.zero_val, suNSchurClassFn_zero h2 U]
  have hlaw := suN_wilsonLoop_area_law h2 hA z0
  have h1 : (fun U : CompactSU N =>
      heatKernelG (suNYM2DSystem N h2) A U * star ((suNYM2DSystem N h2).char z0 U)) =
      fun U => heatKernelG (suNYM2DSystem N h2) A U :=
    funext fun U => by rw [hchar U, star_one, mul_one]
  rw [h1, SUNDomPart.zero_val, suNWeylDimReal_zero, suNCasimir_zero, mul_zero,
    Real.exp_zero, Complex.ofReal_one, mul_one] at hlaw
  exact hlaw

/-- Exact unit Haar normalization of the `U(N)` heat kernel (`N ≥ 1`, `A > 0`). -/
theorem integral_uNHeatKernel_eq_one {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ W : CompactU N, uNHeatKernel N A W ∂(uNHaarMeasure N) = 1 := by
  have : NeZero N := ⟨by omega⟩
  rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).measurable.aemeasurable
    (continuous_uNHeatKernel hN hA).aestronglyMeasurable]
  by_cases h2 : 2 ≤ N
  · have hAN : 0 < A / (N : ℝ) := div_pos hA (by positivity)
    let g (r : Fin N) (p : Circle × CompactSU N) : ℂ :=
      heatKernelG u1YM2DSystem (A / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) *
      heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * p.2)
    have hrew : (fun p : Circle × CompactSU N => uNHeatKernel N A (u1MulSUN N p)) =
        fun p => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N, g r p :=
      funext fun p => uNHeatKernel_u1MulSUN h2 A p.1 p.2
    have hg_int (r : Fin N) : Integrable (g r) (circleHaarMeasure.prod (suNHaarMeasure N)) :=
      (((continuous_heatKernelG u1YM2DSystem hAN).comp (continuous_fst.mul continuous_const)).mul
        ((continuous_heatKernelG (suNYM2DSystem N h2) hA).comp
          (continuous_const.mul continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun r _ => hg_int r]
    have hterm (r : Fin N) :
        ∫ p : Circle × CompactSU N, g r p ∂(circleHaarMeasure.prod (suNHaarMeasure N)) = 1 := by
      dsimp only [g]
      rw [integral_prod_mul
        (f := fun z : Circle => heatKernelG u1YM2DSystem (A / (N : ℝ))
          (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))))
        (g := fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) A
          (((suNCenterZeta N)⁻¹) ^ r.1 * U))]
      have hu1 : ∫ z : Circle, heatKernelG u1YM2DSystem (A / (N : ℝ))
            (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) ∂circleHaarMeasure = 1 := by
        simpa using u1_heatKernel_zpow_shift_integral 0 hAN (Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ)))
      have hsu : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) A
            (((suNCenterZeta N)⁻¹) ^ r.1 * U) ∂(suNHaarMeasure N) = 1 := by
        rw [integral_mul_left_eq_self (μ := suNHaarMeasure N)
          (heatKernelG (suNYM2DSystem N h2) A) (((suNCenterZeta N)⁻¹) ^ r.1),
          integral_suNHeatKernel_eq_one h2 hA]
      rw [hu1, hsu, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN0]
  · obtain rfl : N = 1 := by omega
    have hrew : (fun p : Circle × CompactSU 1 => uNHeatKernel 1 A (u1MulSUN 1 p)) =
        fun p => heatKernelG u1YM2DSystem A p.1 * (1 : ℂ) := funext fun p => by
      have hp2 : p.2.1 0 0 = 1 := by
        have hd : p.2.1.det = 1 := p.2.2.2; simpa [Matrix.det_fin_one] using hd
      have h00 : (u1MulSUN 1 p).1 0 0 = (p.1 : ℂ) := by
        change (p.1 : ℂ) * p.2.1 0 0 = (p.1 : ℂ); rw [hp2, mul_one]
      unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte, mul_one]
      congr 1; exact Subtype.ext h00
    rw [hrew, integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem A z)
      (g := fun _ : CompactSU 1 => (1 : ℂ))]
    have hu1 : ∫ z : Circle, heatKernelG u1YM2DSystem A z ∂circleHaarMeasure = 1 := by
      simpa using u1_heatKernel_zpow_integral 0 hA
    simp [hu1]

/-- **Automatic Unit Partition Function (`U(N)`, `N ≥ 1`):**
on every `PlanarGraph V E F` (with no exterior-face heat-kernel weight), `Z = 1`. -/
theorem uNPlanarPartition_eq_one {N V E F : ℕ} (hN : 1 ≤ N) (Γ : PlanarGraph V E F) :
    uNPlanarExpect N Γ (fun _ => 1) = 1 := by
  have : NeZero N := ⟨by omega⟩
  rw [uNPlanarExpect_eq_faceIntegral hN Γ continuous_const (fun _ _ => rfl)]
  simp_rw [mul_one]
  unfold uNProductMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin F => uNHaarMeasure N)
    (fun f H => uNHeatKernel N (Γ.area f / (N : ℝ)) H)]
  exact Finset.prod_eq_one fun f _ => integral_uNHeatKernel_eq_one hN (div_pos (Γ.area_pos f) (by positivity))

/-- **Automatic Unit Partition Function (`SU(N)`, `N ≥ 2`):**
on every `PlanarGraph V E F` (with no exterior-face heat-kernel weight), `Z = 1`. -/
theorem suNPlanarPartition_eq_one {N V E F : ℕ} (h2 : 2 ≤ N) (Γ : PlanarGraph V E F) :
    suNPlanarExpect N h2 Γ (fun _ => 1) = 1 := by
  rw [suNPlanarExpect_eq_faceIntegral h2 Γ continuous_const (fun _ _ => rfl)]
  simp_rw [mul_one]
  unfold suNProductMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin F => suNHaarMeasure N)
    (fun f H => heatKernelG (suNYM2DSystem N h2) (Γ.area f / (N : ℝ)) H)]
  exact Finset.prod_eq_one fun f _ => integral_suNHeatKernel_eq_one h2 (div_pos (Γ.area_pos f) (by positivity))

/-- **Driver's Exact Reduction Theorem (`U(N)`, `N ≥ 1`):**
for any `PlanarGraph V E F` and any finite list of closed edge walks `γs` on `Γ`, the genuine
edge-variable 2D `U(N)` Yang–Mills expectation equals `uNMultiWordExpect` on the derived face words
`γs.map Γ.loopToFaceWord`. -/
theorem uNPlanarLoopExpect_eq_uNMultiWordExpect {N V E F : ℕ} (hN : 1 ≤ N)
    (Γ : PlanarGraph V E F) (γs : List (List (Fin E × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) :
    uNPlanarLoopExpect N Γ γs =
      uNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area := by
  have hgauge : ∀ h U, uNEdgeMultiLoop N γs (gaugeAct Γ.src Γ.tgt h U) = uNEdgeMultiLoop N γs U := by
    intro h U; unfold uNEdgeMultiLoop; congr 1
    exact List.map_congr_left fun γ hγ => by
      obtain ⟨v₀, hv₀⟩ := hclosed γ hγ
      exact uNEdgeLoopTrace_gaugeAct h U hv₀
  unfold uNPlanarLoopExpect
  rw [uNPlanarExpect_eq_faceIntegral hN Γ (continuous_uNEdgeMultiLoop γs) hgauge]
  unfold uNMultiWordExpect; rw [if_pos Γ.area_pos]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  dsimp only; congr 1
  rw [uNMultiWord_configOfList hN]
  unfold uNEdgeMultiLoop; rw [List.map_map]
  congr 1; exact List.map_congr_left fun γ _ => uNEdgeLoopTrace_axialFromFace Γ γ H

/-- **Driver's Exact Reduction Theorem (`SU(N)`, `N ≥ 2`):**
for any `PlanarGraph V E F` and any finite list of closed edge walks `γs` on `Γ`, the genuine
edge-variable 2D `SU(N)` Yang–Mills expectation equals `suNMultiWordExpect` on the derived face
words `γs.map Γ.loopToFaceWord`. -/
theorem suNPlanarLoopExpect_eq_suNMultiWordExpect {N V E F : ℕ} (h2 : 2 ≤ N)
    (Γ : PlanarGraph V E F) (γs : List (List (Fin E × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) :
    suNPlanarLoopExpect N h2 Γ γs =
      suNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area := by
  have hN : 1 ≤ N := by omega
  have hgauge : ∀ h U, suNEdgeMultiLoop N γs (gaugeAct Γ.src Γ.tgt h U) = suNEdgeMultiLoop N γs U := by
    intro h U; unfold suNEdgeMultiLoop; congr 1
    exact List.map_congr_left fun γ hγ => by
      obtain ⟨v₀, hv₀⟩ := hclosed γ hγ
      exact suNEdgeLoopTrace_gaugeAct h U hv₀
  unfold suNPlanarLoopExpect
  rw [suNPlanarExpect_eq_faceIntegral h2 Γ (continuous_suNEdgeMultiLoop γs) hgauge]
  unfold suNMultiWordExpect; rw [dif_pos h2, if_pos Γ.area_pos]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  dsimp only; congr 1
  rw [suNMultiWord_configOfList hN]
  unfold suNEdgeMultiLoop; rw [List.map_map]
  congr 1; exact List.map_congr_left fun γ _ => suNEdgeLoopTrace_axialFromFace Γ γ H

end

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
