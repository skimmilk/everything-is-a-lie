/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.C1ClosedCurve

/-!
# Continuity and Edge-Subdivision Invariance of Lévy's Master Field

Provides two foundational theorems connecting polygonal planar maps to curved `C¹` planar maps:

1. **Continuity of Lévy's Master Field in Face Areas (`continuous_levyMasterField`):**
   proves that `t ↦ levyMasterField w t` is continuous on `Fin r → ℝ` for every face word `w`.
2. **Exact Edge-Subdivision Invariance (`uNPlanarLoopExpect_subdivision_eq`,
   `masterField_subdivision_eq`):**
   proves via exact Haar-measure pushforward on `CompactU N` that subdividing each edge of a
   `PlanarGraph` into a disjoint nonempty chain of edges preserves `uNPlanarLoopExpect N` for
   every `N ≥ 1`, and hence preserves `levyMasterField` identically in the `N → ∞` limit.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Continuity of `levyMasterRay` and `levyMasterField` in Face Areas -/

lemma continuous_wordArea {r : ℕ} (w : FaceWord r) :
    Continuous (fun t : Fin r → ℝ => wordArea w t) := by
  induction w with
  | nil => simp [wordArea]; exact continuous_const
  | cons a w ih =>
    simp only [wordArea, List.map_cons, List.sum_cons]
    exact (continuous_apply a.1).add ih

/-- Joint continuity of `levyMasterRay w t s` in `(t, s) : (Fin r → ℝ) × ℝ`. -/
theorem continuous_levyMasterRay {r : ℕ} :
    ∀ (n : ℕ) (w : FaceWord r), w.length ≤ n →
      Continuous (fun p : (Fin r → ℝ) × ℝ => levyMasterRay w p.1 p.2) := by
  intro n
  induction n with
  | zero =>
    intro w hlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hw
    simp_rw [levyMasterRay_nil]
    exact continuous_const
  | succ n ih =>
    intro w hlen
    by_cases hw : w = []
    · subst hw; simp_rw [levyMasterRay_nil]; exact continuous_const
    · have hforc_cont : Continuous (fun p : (Fin r → ℝ) × ℝ => levyForcing w p.1 p.2) := by
        unfold levyForcing
        refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
        by_cases h : p < q ∧ (w[p]).1 = (w[q]).1
        · simp only [dif_pos h]
          have hL := ih (splitWordLeft w p q) (by have := splitWordLeft_length_lt w h.1; omega)
          have hR := ih (splitWordRight w p q) (by have := splitWordRight_length_lt w h.1; omega)
          exact ((((continuous_apply (w[p]).1).comp continuous_fst).mul continuous_const).mul hL).mul hR
        · simp only [dif_neg h]; exact continuous_const
      have hlam_cont : Continuous (fun t : Fin r → ℝ => wordArea w t / 2) :=
        (continuous_wordArea w).div_const 2
      let G : (Fin r → ℝ) → ℝ → ℝ := fun t u => Real.exp ((wordArea w t / 2) * u) * levyForcing w t u
      have hG_cont : Continuous (fun q : (Fin r → ℝ) × ℝ => G q.1 q.2) :=
        (Real.continuous_exp.comp ((hlam_cont.comp continuous_fst).mul continuous_snd)).mul hforc_cont
      have hG_scaled : Continuous (fun q : ((Fin r → ℝ) × ℝ) × ℝ => G q.1.1 (q.1.2 * q.2)) :=
        hG_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).mul continuous_snd))
      have hint_unit : Continuous (fun p : (Fin r → ℝ) × ℝ =>
          ∫ v in (0 : ℝ)..1, G p.1 (p.2 * v)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_scaled 0 1
      have hint_eq : ∀ p : (Fin r → ℝ) × ℝ,
          ∫ u in (0 : ℝ)..p.2, G p.1 u = p.2 * ∫ v in (0 : ℝ)..1, G p.1 (p.2 * v) := by
        intro p
        by_cases hs : p.2 = 0
        · simp [hs]
        · have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
            (f := G p.1) (c := p.2)
          rw [mul_zero, mul_one] at h; exact h.symm
      have hint_cont : Continuous (fun p : (Fin r → ℝ) × ℝ => ∫ u in (0 : ℝ)..p.2, G p.1 u) := by
        simp_rw [hint_eq]
        exact continuous_snd.mul hint_unit
      have hrew : (fun p : (Fin r → ℝ) × ℝ => levyMasterRay w p.1 p.2) =
          fun p => Real.exp (-(wordArea w p.1 / 2) * p.2) *
            (1 + ∫ u in (0 : ℝ)..p.2, G p.1 u) :=
        funext fun p => levyMasterRay_eq_of_ne_nil hw p.1 p.2
      rw [hrew]
      exact (Real.continuous_exp.comp (((hlam_cont.comp continuous_fst).neg).mul continuous_snd)).mul
        (continuous_const.add hint_cont)

/-- Continuity of Lévy's master field `t ↦ levyMasterField w t` in the face-area vector `t`. -/
theorem continuous_levyMasterField {r : ℕ} (w : FaceWord r) :
    Continuous (fun t : Fin r → ℝ => levyMasterField w t) :=
  (continuous_levyMasterRay w.length w le_rfl).comp (continuous_id.prodMk continuous_const)

/-! ### 2. Exact Edge-Subdivision Invariance via `U(N)` Haar Pushforward -/

/-- Recursive oriented holonomy along a list of `dirs : List Bool` evaluated on `Fin dirs.length → G`. -/
def chainHol {N : ℕ} : (dirs : List Bool) → (Fin dirs.length → CompactU N) → CompactU N
  | [], _ => 1
  | b :: bs, g => (if b then g 0 else (g 0)⁻¹) * chainHol bs (fun k => g k.succ)

lemma chainHol_eq_edgePathHol {N E₂ : ℕ} (U : Fin E₂ → CompactU N) :
    ∀ (L : List (Fin E₂ × Bool)),
      edgePathHol U L = chainHol (L.map Prod.snd)
        (fun k => U (L[k.1]'(by simpa using k.2)).1)
  | [] => rfl
  | s :: w => by
    change (if s.2 then U s.1 else (U s.1)⁻¹) * edgePathHol U w =
      (if s.2 then U s.1 else (U s.1)⁻¹) *
        chainHol (w.map Prod.snd) (fun k => U (w[k.1]'(by simpa using k.2)).1)
    congr 1
    exact chainHol_eq_edgePathHol U w

/-- Oriented product of independent Haar-random elements along a nonempty chain preserves Haar
measure on `CompactU N` (`N ≥ 1`). -/
lemma measurePreserving_chainHol {N : ℕ} (hN : 1 ≤ N) (dirs : List Bool) (hne : dirs ≠ []) :
    MeasurePreserving (chainHol (N := N) dirs)
      (Measure.pi fun _ : Fin dirs.length => uNHaarMeasure N)
      (uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  revert hne
  induction dirs with
  | nil => intro h; exact absurd rfl h
  | cons b bs ih =>
    intro _
    have hstep_b : MeasurePreserving (fun x : CompactU N => if b then x else x⁻¹)
        (uNHaarMeasure N) (uNHaarMeasure N) := by
      cases b
      · simpa using measurePreserving_inv_uN N
      · exact MeasurePreserving.id (uNHaarMeasure N)
    cases bs with
    | nil =>
      have h1 : MeasurePreserving (fun g : Fin [b].length → CompactU N => g 0)
          (Measure.pi fun _ : Fin [b].length => uNHaarMeasure N) (uNHaarMeasure N) :=
        measurePreserving_eval (fun _ : Fin [b].length => uNHaarMeasure N) 0
      have hrew : chainHol (N := N) [b] =
          (fun x : CompactU N => if b then x else x⁻¹) ∘ (fun g : Fin [b].length → CompactU N => g 0) := by
        funext g; simp [chainHol]
      rw [hrew]
      exact hstep_b.comp h1
    | cons b' bs' =>
      have ih' := ih (List.cons_ne_nil b' bs')
      let headTail : (Fin (b :: b' :: bs').length → CompactU N) →
          CompactU N × (Fin (b' :: bs').length → CompactU N) :=
        fun g => (g 0, fun k => g k.succ)
      have hht : MeasurePreserving headTail
          (Measure.pi fun _ : Fin (b :: b' :: bs').length => uNHaarMeasure N)
          ((uNHaarMeasure N).prod (Measure.pi fun _ : Fin (b' :: bs').length => uNHaarMeasure N)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (b :: b' :: bs').length => uNHaarMeasure N) 0
      have hprod_map : MeasurePreserving
          (fun p : CompactU N × (Fin (b' :: bs').length → CompactU N) =>
            (if b then p.1 else p.1⁻¹, chainHol (b' :: bs') p.2))
          ((uNHaarMeasure N).prod (Measure.pi fun _ : Fin (b' :: bs').length => uNHaarMeasure N))
          ((uNHaarMeasure N).prod (uNHaarMeasure N)) :=
        hstep_b.prod ih'
      have hmul_mp : MeasurePreserving (fun p : CompactU N × CompactU N => p.1 * p.2)
          ((uNHaarMeasure N).prod (uNHaarMeasure N)) (uNHaarMeasure N) := by
        refine ⟨continuous_mul.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply continuous_mul.measurable hs, Measure.prod_apply (continuous_mul.measurable hs)]
        have hslice : ∀ x : CompactU N,
            uNHaarMeasure N (Prod.mk x ⁻¹' ((fun p : CompactU N × CompactU N => p.1 * p.2) ⁻¹' s)) =
              uNHaarMeasure N s := fun x =>
          (measurePreserving_mul_left (uNHaarMeasure N) x).measure_preimage hs.nullMeasurableSet
        simp_rw [hslice, lintegral_const, measure_univ, mul_one]
      have hcomp_eq : chainHol (N := N) (b :: b' :: bs') =
          (fun p : CompactU N × CompactU N => p.1 * p.2) ∘
          (fun p : CompactU N × (Fin (b' :: bs').length → CompactU N) =>
            (if b then p.1 else p.1⁻¹, chainHol (b' :: bs') p.2)) ∘
          headTail := by funext g; rfl
      rw [hcomp_eq]
      exact (hmul_mp.comp hprod_map).comp hht

/-- Product-Haar measure preservation for a disjoint partition of `Fin E₂` into nonempty edge
chains indexed by `Fin E₁`. -/
lemma measurePreserving_subdivisionHol {N E₁ E₂ : ℕ} (hN : 1 ≤ N)
    (chain : Fin E₁ → List (Fin E₂ × Bool))
    (hne : ∀ e, chain e ≠ [])
    (part : (Σ e : Fin E₁, Fin (chain e).length) ≃ Fin E₂)
    (hpart : ∀ e (k : Fin (chain e).length), ((chain e)[k.1]'k.2).1 = part ⟨e, k⟩) :
    MeasurePreserving
      (fun U : Fin E₂ → CompactU N => fun e : Fin E₁ => edgePathHol U (chain e))
      (Measure.pi fun _ : Fin E₂ => uNHaarMeasure N)
      (Measure.pi fun _ : Fin E₁ => uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  let part' : (Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length) ≃ Fin E₂ :=
    (Equiv.sigmaCongrRight fun e => finCongr (List.length_map Prod.snd)).trans part
  let reidx : (Fin E₂ → CompactU N) → (Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length) → CompactU N :=
    fun U p => U (part' p)
  have h1 : MeasurePreserving reidx
      (Measure.pi fun _ : Fin E₂ => uNHaarMeasure N)
      (Measure.pi fun _ : Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length => uNHaarMeasure N) := by
    have hmeas : Measurable reidx :=
      measurable_pi_lambda _ fun p => measurable_pi_apply (part' p)
    refine ⟨hmeas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : reidx ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : Fin E₂ => s (part'.symm j)) := by
      ext U; constructor
      · intro hU j _
        have h := hU (part'.symm j) (Set.mem_univ _)
        dsimp only [reidx] at h
        rwa [part'.apply_symm_apply] at h
      · intro hU p _
        have h := hU (part' p) (Set.mem_univ _)
        dsimp only at h
        rwa [part'.symm_apply_apply] at h
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp part'.symm (fun p => uNHaarMeasure N (s p))
  let uncurry : ((e : Fin E₁) → Fin ((chain e).map Prod.snd).length → CompactU N) →
      (Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length) → CompactU N :=
    fun W p => W p.1 p.2
  let curry : ((Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length) → CompactU N) →
      (e : Fin E₁) → Fin ((chain e).map Prod.snd).length → CompactU N :=
    fun W e k => W ⟨e, k⟩
  have hcurry_meas : Measurable curry :=
    measurable_pi_lambda _ fun e => measurable_pi_lambda _ fun k =>
      measurable_pi_apply (⟨e, k⟩ : Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length)
  have huncurry_meas : Measurable uncurry :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have huncurry_mp : MeasurePreserving uncurry
      (Measure.pi fun e : Fin E₁ =>
        Measure.pi fun _ : Fin ((chain e).map Prod.snd).length => uNHaarMeasure N)
      (Measure.pi fun _ : Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length => uNHaarMeasure N) := by
    refine ⟨huncurry_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply huncurry_meas (MeasurableSet.univ_pi hs)]
    have hpre : uncurry ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun e : Fin E₁ =>
          Set.univ.pi (fun k : Fin ((chain e).map Prod.snd).length => s ⟨e, k⟩)) := by
      ext W; constructor
      · intro hW e _ k _; exact hW ⟨e, k⟩ (Set.mem_univ _)
      · intro hW ⟨e, k⟩ _; exact hW e (Set.mem_univ _) k (Set.mem_univ _)
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma
      (fun p : Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length => uNHaarMeasure N (s p))).symm
  have h2 : MeasurePreserving curry
      (Measure.pi fun _ : Σ e : Fin E₁, Fin ((chain e).map Prod.snd).length => uNHaarMeasure N)
      (Measure.pi fun e : Fin E₁ =>
        Measure.pi fun _ : Fin ((chain e).map Prod.snd).length => uNHaarMeasure N) := by
    refine ⟨hcurry_meas, ?_⟩
    rw [← huncurry_mp.map_eq, Measure.map_map hcurry_meas huncurry_meas]
    have hcomp : curry ∘ uncurry = id := by funext W e k; rfl
    rw [hcomp, Measure.map_id]
  have h3 : MeasurePreserving
      (fun W : (e : Fin E₁) → Fin ((chain e).map Prod.snd).length → CompactU N =>
        fun e => chainHol ((chain e).map Prod.snd) (W e))
      (Measure.pi fun e : Fin E₁ =>
        Measure.pi fun _ : Fin ((chain e).map Prod.snd).length => uNHaarMeasure N)
      (Measure.pi fun _ : Fin E₁ => uNHaarMeasure N) :=
    measurePreserving_pi _ _ fun e =>
      measurePreserving_chainHol hN ((chain e).map Prod.snd) (by simp [hne e])
  have hcomp_eq : (fun U : Fin E₂ → CompactU N => fun e : Fin E₁ => edgePathHol U (chain e)) =
      (fun W => fun e => chainHol ((chain e).map Prod.snd) (W e)) ∘ curry ∘ reidx := by
    funext U e
    rw [chainHol_eq_edgePathHol U (chain e)]
    dsimp only [Function.comp_def, curry, reidx]
    congr 1; funext k
    exact congrArg U (hpart e ⟨k.1, by simpa using k.2⟩)
  rw [hcomp_eq]
  exact (h3.comp h2).comp h1

/-- Exact finite-`N` `U(N)` expectation invariance under subdividing edges into disjoint nonempty
chains, whenever face boundaries and loop walks match up to cyclic shifts (conjugation). -/
theorem uNPlanarLoopExpect_subdivision_eq {N V₁ E₁ V₂ E₂ F : ℕ} (hN : 1 ≤ N)
    (Γ₁ : PlanarGraph V₁ E₁ F) (Γ₂ : PlanarGraph V₂ E₂ F)
    (faceEquiv : Fin F ≃ Fin F)
    (harea : ∀ f : Fin F, Γ₂.area (faceEquiv f) = Γ₁.area f)
    (chain : Fin E₁ → List (Fin E₂ × Bool))
    (hne : ∀ e, chain e ≠ [])
    (part : (Σ e : Fin E₁, Fin (chain e).length) ≃ Fin E₂)
    (hpart : ∀ e (k : Fin (chain e).length), ((chain e)[k.1]'k.2).1 = part ⟨e, k⟩)
    (hface_conj : ∀ (f : Fin F) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γ₂.faceBoundary (faceEquiv f)) =
        g * edgePathHol (fun e => edgePathHol U (chain e)) (Γ₁.faceBoundary f) * g⁻¹)
    {C₁ : List (Fin E₁ × Bool)} {C₂ : List (Fin E₂ × Bool)}
    (hloop_conj : ∀ U : Fin E₂ → CompactU N,
      ∃ g : CompactU N, edgePathHol U C₂ =
        g * edgePathHol (fun e => edgePathHol U (chain e)) C₁ * g⁻¹) :
    uNPlanarLoopExpect N Γ₂ [C₂] = uNPlanarLoopExpect N Γ₁ [C₁] := by
  let Φ : (Fin E₂ → CompactU N) → (Fin E₁ → CompactU N) :=
    fun U e => edgePathHol U (chain e)
  have hmp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin E₂ => uNHaarMeasure N)
      (Measure.pi fun _ : Fin E₁ => uNHaarMeasure N) :=
    measurePreserving_subdivisionHol hN chain hne part hpart
  have hdens : ∀ U : Fin E₂ → CompactU N, uNPlanarDensity N Γ₂ U = uNPlanarDensity N Γ₁ (Φ U) := by
    intro U
    unfold uNPlanarDensity
    rw [← Equiv.prod_comp faceEquiv]
    refine Finset.prod_congr rfl fun f _ => ?_
    obtain ⟨g, hg⟩ := hface_conj f U
    rw [harea f, hg, uNHeatKernel_conj hN]
  have hloop : ∀ U : Fin E₂ → CompactU N, uNEdgeMultiLoop N [C₂] U = uNEdgeMultiLoop N [C₁] (Φ U) := by
    intro U
    simp only [uNEdgeMultiLoop, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      uNEdgeLoopTrace]
    obtain ⟨g, hg⟩ := hloop_conj U
    rw [hg]
    congr 1
    change ((g.1 * (edgePathHol (Φ U) C₁).1) * g⁻¹.1).trace = (edgePathHol (Φ U) C₁).1.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hinv : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [hinv, Matrix.one_mul]
  unfold uNPlanarLoopExpect uNPlanarExpect
  have hrew : (fun U : Fin E₂ → CompactU N => uNPlanarDensity N Γ₂ U * uNEdgeMultiLoop N [C₂] U) =
      (fun V : Fin E₁ → CompactU N => uNPlanarDensity N Γ₁ V * uNEdgeMultiLoop N [C₁] V) ∘ Φ :=
    funext fun U => by simp only [Function.comp_def, hdens U, hloop U]
  rw [hrew]
  have hcont : Continuous (fun V : Fin E₁ → CompactU N =>
      uNPlanarDensity N Γ₁ V * uNEdgeMultiLoop N [C₁] V) :=
    (continuous_uNPlanarDensity hN Γ₁).mul (continuous_uNEdgeMultiLoop [C₁])
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable).symm

/-- **Exact Edge-Subdivision Invariance of Lévy's Master Field:**
deduced directly from `uNPlanarLoopExpect_subdivision_eq` in the `N → ∞` limit via
`tendsto_nhds_unique`. -/
theorem masterField_subdivision_eq {V₁ E₁ V₂ E₂ F : ℕ}
    (Γ₁ : PlanarGraph V₁ E₁ F) (Γ₂ : PlanarGraph V₂ E₂ F)
    (faceEquiv : Fin F ≃ Fin F)
    (harea : ∀ f : Fin F, Γ₂.area (faceEquiv f) = Γ₁.area f)
    (chain : Fin E₁ → List (Fin E₂ × Bool))
    (hne : ∀ e, chain e ≠ [])
    (part : (Σ e : Fin E₁, Fin (chain e).length) ≃ Fin E₂)
    (hpart : ∀ e (k : Fin (chain e).length), ((chain e)[k.1]'k.2).1 = part ⟨e, k⟩)
    (hface_conj : ∀ (N : ℕ) (f : Fin F) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γ₂.faceBoundary (faceEquiv f)) =
        g * edgePathHol (fun e => edgePathHol U (chain e)) (Γ₁.faceBoundary f) * g⁻¹)
    {C₁ : List (Fin E₁ × Bool)} {C₂ : List (Fin E₂ × Bool)}
    (hC₁ : ∃ v₁ : Fin V₁, IsClosedWalk Γ₁.src Γ₁.tgt v₁ C₁)
    (hC₂ : ∃ v₂ : Fin V₂, IsClosedWalk Γ₂.src Γ₂.tgt v₂ C₂)
    (hloop_conj : ∀ (N : ℕ) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U C₂ =
        g * edgePathHol (fun e => edgePathHol U (chain e)) C₁ * g⁻¹) :
    levyMasterField (Γ₂.loopToFaceWord C₂) Γ₂.area =
      levyMasterField (Γ₁.loopToFaceWord C₁) Γ₁.area := by
  have h1 : Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ₁ [C₁]) atTop
      (nhds (levyMasterField (Γ₁.loopToFaceWord C₁) Γ₁.area : ℂ)) := by
    have h := (tendsto_planarLoopExpect_factorization Γ₁ [C₁]
      (fun γ hγ => (List.mem_singleton.mp hγ) ▸ hC₁)).1
    simpa using h
  have h2 : Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ₂ [C₂]) atTop
      (nhds (levyMasterField (Γ₂.loopToFaceWord C₂) Γ₂.area : ℂ)) := by
    have h := (tendsto_planarLoopExpect_factorization Γ₂ [C₂]
      (fun γ hγ => (List.mem_singleton.mp hγ) ▸ hC₂)).1
    simpa using h
  have hev : (fun N : ℕ => uNPlanarLoopExpect N Γ₂ [C₂]) =ᶠ[atTop]
      (fun N : ℕ => uNPlanarLoopExpect N Γ₁ [C₁]) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact uNPlanarLoopExpect_subdivision_eq hN Γ₁ Γ₂ faceEquiv harea chain hne part hpart
      (hface_conj N) (hloop_conj N)
  have hEq : (levyMasterField (Γ₂.loopToFaceWord C₂) Γ₂.area : ℂ) =
      (levyMasterField (Γ₁.loopToFaceWord C₁) Γ₁.area : ℂ) :=
    tendsto_nhds_unique h2 (h1.congr' hev.symm)
  exact Complex.ofReal_injective hEq

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
