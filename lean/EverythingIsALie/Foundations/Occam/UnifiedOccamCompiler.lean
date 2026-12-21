/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.DataProvenanceAndLimits
import EverythingIsALie.Foundations.Occam.OccamTheorySelector

/-!
# Unified Provenance-Tagged, Dof-Aware, Lie-vs-Structureless Occam Compiler

Single unified Occam theory-selection pipeline integrating provenance tags, observable-domain
gating, general one-sided limits (`DataProvenanceAndLimits.lean`), pre-registered dof-aware
covariance `χ²` thresholds, non-Lie `StructurelessBaseline`, output-side `paramsOn` ranking
without hidden tie-breaking, and active `M`-model look-elsewhere volume-fraction bounds.

## Contents
1. **Non-Lie `StructurelessBaseline (n_t n_f)` (`structurelessBaseline_exact`):** proves
   `paramsOn = n_t + n_f`, `testedParamsOn = n_t`, `testedPredictionsOn = 0`,
   `futurePredictionsOn = 0`, nonzero Lebesgue volume, and trivial `χ² = 0` saturation.
2. **Unified Pure-Data Occam Pipeline (`UnifiedCandidateSummary`, `UnifiedOccamReport`,
   `runUnifiedOccamSelection`, `CertifiedUnifiedCandidate`, `runUnifiedOccamSelection_sound`):**
   global `paramsOn` minimality without hidden symbol/field-count tie-breaking, full survivor
   completeness, and negative `beatsStructureless = false` completeness.
3. **First-Class Direct-Readings-Only Split (`DomainBenchmarkReport`, `DualRunReport`,
   `runDirectReadingsOnly`, `runWithDirectOnlySplit`, `direct_readings_only_excludes_model_inferred`):**
   automatically drops every domain containing any `modelInferred` input in the direct-readings-only
   run and reports both runs side by side.
4. **Benchmark A (Gauge-Only Negative Headline):** on PDG 2024 `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` (tagged
   `modelInferred`) with LHC/LEP/Super-K limits, floating-threshold MSSM and Split-SUSY both
   collapse to `paramsOn = 3, dof = 0` and tie `StructurelessBaseline 3 0` (`beatsStructureless =
   false`). Gauge-only models are also refused on cosmological datasets via `canScoreModel`.

See `ElectroweakSirlinForwardMap.lean` and `LieVsStructurelessBenchmarks.lean` for the companion
multi-domain Lie-vs-Structureless benchmark suite and dual-run report.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Non-Lie `StructurelessBaseline` -/

/-- Unconstrained non-Lie baseline allowing every point in `Obs (n_t + n_f)`. -/
def structurelessOutcomeSet (n_t n_f : ℕ) : Set (Obs (n_t + n_f)) := Set.univ

private lemma testedProj_image_univ (n_t n_f : ℕ) :
    testedProj n_t n_f '' (Set.univ : Set (Obs (n_t + n_f))) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ⟨fun k => if h : k.1 < n_t then y ⟨k.1, h⟩ else 0,
    Set.mem_univ _, funext fun i => by simp [testedProj, i.isLt]⟩

/-- **Structureless Baseline Exactness:** `StructurelessBaseline n_t n_f` consumes all
`n_t + n_f` parameters (`n_t` tested), makes `0` tested and `0` future predictions, has
nonzero Lebesgue volume, and fits any `Measurement n_t` at `χ² = 0` (`dof = 0`, saturated). -/
theorem structurelessBaseline_exact (n_t n_f : ℕ) (D : Measurement n_t) :
    paramsOn id (structurelessOutcomeSet n_t n_f) = n_t + n_f ∧
      testedParamsOn n_t n_f id (structurelessOutcomeSet n_t n_f) = n_t ∧
      testedPredictionsOn n_t n_f id (structurelessOutcomeSet n_t n_f) = 0 ∧
      futurePredictionsOn n_t n_f id (structurelessOutcomeSet n_t n_f) = 0 ∧
      volume (structurelessOutcomeSet n_t n_f) ≠ 0 ∧
      ∃ y ∈ structurelessOutcomeSet n_t n_f,
        testedProj n_t n_f y = D.mean ∧ chi2 D (testedProj n_t n_f y) = 0 := by
  have hp : paramsOn id (structurelessOutcomeSet n_t n_f) = n_t + n_f := by
    simpa [paramsOn, structurelessOutcomeSet] using (paramDim_univ (n := n_t + n_f))
  have ht : testedParamsOn n_t n_f id (structurelessOutcomeSet n_t n_f) = n_t := by
    unfold testedParamsOn paramsOn structurelessOutcomeSet
    rw [Function.comp_id, testedProj_image_univ]; exact paramDim_univ
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hp ht
  have hvol : volume (structurelessOutcomeSet n_t n_f) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds (μ := volume)
      (univ_mem (f := 𝓝 (0 : Obs (n_t + n_f))))).ne'
  refine ⟨hp, ht, by omega, by omega, hvol,
    fun k => if h : k.1 < n_t then D.mean ⟨k.1, h⟩ else 0, Set.mem_univ _, ?_, ?_⟩
  · funext i; simp [testedProj, i.isLt]
  · have hEq : testedProj n_t n_f (fun k => if h : k.1 < n_t then D.mean ⟨k.1, h⟩ else 0) =
        D.mean := funext fun i => by simp [testedProj, i.isLt]
    rw [hEq, chi2_mean]

/-! ## 2. Pure-Data Unified Occam Pipeline & Soundness/Optimality/Completeness -/

/-- Pure-data candidate summary (zero `Prop` fields). `extraDofTieBreak` is carried purely as
metadata and is NEVER used to break output-side `paramsOn` (`dials`) ties. -/
structure UnifiedCandidateSummary where
  name : String
  isLieModel : Bool
  testedObs : ℕ
  futureObs : ℕ
  dials : ℕ
  testedDials : ℕ
  consistent : Bool
  coversObservables : Bool
  satisfiesLimits : Bool
  fitsChi2 : Bool
  chi2Bound : Option ℚ
  extraDofTieBreak : Option ℕ
  deriving DecidableEq, Repr

def UnifiedCandidateSummary.testedDof (s : UnifiedCandidateSummary) : ℕ :=
  s.testedObs - s.testedDials

def UnifiedCandidateSummary.futurePredictions (s : UnifiedCandidateSummary) : ℕ :=
  s.futureObs - (s.dials - s.testedDials)

def UnifiedCandidateSummary.isSaturated (s : UnifiedCandidateSummary) : Bool :=
  s.testedDof == 0

def UnifiedCandidateSummary.survives (s : UnifiedCandidateSummary) : Bool :=
  s.consistent && s.coversObservables && s.satisfiesLimits && s.fitsChi2

/-- Complete pure-data report from the unified Occam selection pipeline. -/
structure UnifiedOccamReport where
  menuSize : ℕ
  preRegisteredAlpha : PreRegisteredAlpha
  bonferroniAlpha : ℚ
  hasModelInferredInput : Bool
  inferredAssumptions : List String
  survivors : List UnifiedCandidateSummary
  minDials : Option ℕ
  tiedMinParamWinners : List UnifiedCandidateSummary
  beatsStructureless : Bool
  lookElsewhereFractionBound : ℚ
  deriving DecidableEq, Repr

/-- Exact minimum `dials` (`paramsOn`) over a list of summaries, if nonempty. -/
def minDialsOf : List UnifiedCandidateSummary → Option ℕ
  | [] => none
  | s :: ss => some (ss.foldl (fun m x => min m x.dials) s.dials)

/-- Unified output-side Occam selector: filters to surviving candidates, returns ALL survivors
achieving the global minimum `dials = paramsOn` (no hidden tie-breaking), and attaches
provenance flags, Bonferroni `α / M`, and the `M`-model look-elsewhere fraction bound. -/
def runUnifiedOccamSelection (pool : List UnifiedCandidateSummary) (α : PreRegisteredAlpha)
    (hasInferred : Bool) (assumptions : List String) (leSpec : LookElsewhereSpec) :
    UnifiedOccamReport :=
  let surv := pool.filter (·.survives)
  let minD := minDialsOf surv
  let winners := match minD with
    | none => []
    | some m => surv.filter fun s => s.dials == m
  let beats := winners.any fun w =>
    decide (w.dials < w.testedObs + w.futureObs ∧ 0 < w.testedDof)
  ⟨pool.length, α, α.bonferroni pool.length, hasInferred, assumptions, surv, minD, winners, beats,
    lookElsewhereFractionBound pool.length leSpec.n leSpec.r leSpec.K leSpec.R leSpec.lam leSpec.tau⟩

private lemma foldl_min_spec (xs : List UnifiedCandidateSummary) (acc : ℕ) :
    let m := xs.foldl (fun a x => min a x.dials) acc
    m ≤ acc ∧ (∀ x ∈ xs, m ≤ x.dials) ∧ (m = acc ∨ ∃ x ∈ xs, x.dials = m) := by
  induction xs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
  | cons y ys ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min acc y.dials)
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact h1.trans (min_le_right _ _)
      · exact h2 x hys
    · rcases h3 with heq | ⟨x, hx, hxm⟩
      · by_cases hle : acc ≤ y.dials
        · exact Or.inl (heq.trans (min_eq_left hle))
        · exact Or.inr ⟨y, List.mem_cons_self .., (heq.trans (min_eq_right (le_of_not_ge hle))).symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxm⟩

theorem minDialsOf_spec {xs : List UnifiedCandidateSummary} {m : ℕ}
    (h : minDialsOf xs = some m) :
    (∀ x ∈ xs, m ≤ x.dials) ∧ ∃ x ∈ xs, x.dials = m := by
  cases xs with
  | nil => simp [minDialsOf] at h
  | cons y ys =>
    simp only [minDialsOf, Option.some.injEq] at h; subst h
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec ys y.dials
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hys; exact h1; exact h2 x hys
    · rcases h3 with heq | ⟨x, hx, hxm⟩
      · exact ⟨y, List.mem_cons_self .., heq.symm⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hxm⟩

/-- Candidate certified against tagged dataset `D`, total-covariance measurement `M`, and
pre-registered significance level `α`. Supports both Gaussian `χ²` tests (`usesChi2 = true`)
and one-sided neutrality-limit tests (`usesChi2 = false`, where `chi2Bound = none`). -/
structure CertifiedUnifiedCandidate (n_t n_f : ℕ)
    (D : TaggedMeasurement n_t) (M : Measurement n_t) (α : PreRegisteredAlpha) where
  summary : UnifiedCandidateSummary
  supportedTags : List ObservableTag
  outcomeSet : Set (Obs (n_t + n_f))
  limitEval : OneSidedLimit → ℝ
  usesChi2 : Bool
  obs_eq : summary.testedObs = n_t ∧ summary.futureObs = n_f
  paramDim_eq : paramsOn id outcomeSet = summary.dials
  testedParamDim_eq : testedParamsOn n_t n_f id outcomeSet = summary.testedDials
  covers_eq : summary.coversObservables = canScoreModel D.measuredTags supportedTags
  limits_iff : summary.satisfiesLimits = true ↔ ∀ L ∈ D.limits, L.satisfiedBy (limitEval L)
  fits_iff : summary.fitsChi2 = true ↔
    if usesChi2 then
      (testedProj n_t n_f '' outcomeSet ∩
        chi2Ellipsoid M (chi2ThresholdRadius summary.testedDof α)).Nonempty
    else
      (testedProj n_t n_f '' outcomeSet ∩ confBox M 1).Nonempty
  chi2_sound : ∀ q, summary.chi2Bound = some q →
    ∃ y ∈ outcomeSet,
      chi2 M (testedProj n_t n_f y) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (chi2CritOfDof summary.testedDof α : ℝ)

/-- Canonical certified `StructurelessBaseline` candidate for any `(n_t, n_f, D, M, α)`. -/
def mkStructurelessCandidate (n_t n_f : ℕ) (D : TaggedMeasurement n_t) (M : Measurement n_t)
    (α : PreRegisteredAlpha) (usesChi2 : Bool := true) :
    CertifiedUnifiedCandidate n_t n_f D M α where
  summary := ⟨"StructurelessBaseline", false, n_t, n_f, n_t + n_f, n_t, true, true, true, true,
    if usesChi2 then some 0 else none, none⟩
  supportedTags := D.measuredTags
  outcomeSet := structurelessOutcomeSet n_t n_f
  limitEval := fun L => (L.bound : ℝ)
  usesChi2 := usesChi2
  obs_eq := ⟨rfl, rfl⟩
  paramDim_eq := (structurelessBaseline_exact n_t n_f M).1
  testedParamDim_eq := (structurelessBaseline_exact n_t n_f M).2.1
  covers_eq := by symm; exact (canScoreModel_eq_true_iff _ _).mpr fun _ ht => ht
  limits_iff := by
    simp only [true_iff]; intro L _; cases h : L.dir <;> simp [OneSidedLimit.satisfiedBy, h]
  fits_iff := by
    obtain ⟨y, hy, hyMean, hchi0⟩ := (structurelessBaseline_exact n_t n_f M).2.2.2.2.2
    simp only [true_iff]
    split_ifs
    · refine ⟨testedProj n_t n_f y, ⟨y, hy, rfl⟩, ?_⟩
      rw [mem_chi2Ellipsoid_thresholdRadius_iff, hchi0]
      exact_mod_cast chi2CritOfDof_nonneg _ α
    · exact ⟨testedProj n_t n_f y, ⟨y, hy, rfl⟩, hyMean ▸ mean_mem_confBox M zero_le_one⟩
  chi2_sound := fun q hq => by
    cases usesChi2
    · simp at hq
    · simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
      obtain ⟨y, hy, _, hchi0⟩ := (structurelessBaseline_exact n_t n_f M).2.2.2.2.2
      exact ⟨y, hy, by rw [hchi0]; norm_num, by exact_mod_cast chi2CritOfDof_nonneg _ α⟩

private lemma survives_iff_certified {n_t n_f : ℕ} {D : TaggedMeasurement n_t} {M : Measurement n_t}
    {α : PreRegisteredAlpha} (c : CertifiedUnifiedCandidate n_t n_f D M α) :
    c.summary.survives = true ↔
      c.summary.consistent = true ∧
      (∀ t ∈ D.measuredTags, t ∈ c.supportedTags) ∧
      (∀ L ∈ D.limits, L.satisfiedBy (c.limitEval L)) ∧
      (if c.usesChi2 then
        (testedProj n_t n_f '' c.outcomeSet ∩
          chi2Ellipsoid M (chi2ThresholdRadius c.summary.testedDof α)).Nonempty
      else (testedProj n_t n_f '' c.outcomeSet ∩ confBox M 1).Nonempty) := by
  simp only [UnifiedCandidateSummary.survives, Bool.and_eq_true, c.covers_eq,
    canScoreModel_eq_true_iff, c.limits_iff, c.fits_iff, and_assoc]

/-- **Unified Soundness, Global `paramsOn` Optimality & Negative Completeness Theorem:**
1. Every winner in `tiedMinParamWinners` is consistent, covers all dataset observables, obeys
   every `OneSidedLimit`, passes the pre-registered dof-aware fit gate, is either flagged
   `isSaturated = true` or has positive `testedPredictionsOn`, and achieves the global minimum
   `paramsOn` over all surviving candidates in `pool`.
2. Every surviving candidate achieving `minDials` is included in `tiedMinParamWinners` (no
   hidden tie-breaking).
3. When `n_f = 0` and `beatsStructureless = false`, NO surviving candidate in `pool` has
   `testedParamsOn n_t 0 id c.outcomeSet < n_t`. -/
theorem runUnifiedOccamSelection_sound {n_t n_f : ℕ} {D : TaggedMeasurement n_t}
    {M : Measurement n_t} {α : PreRegisteredAlpha}
    (pool : List (CertifiedUnifiedCandidate n_t n_f D M α)) (leSpec : LookElsewhereSpec) :
    let rep := runUnifiedOccamSelection (pool.map (·.summary)) α
      (hasModelInferredInput D) (inferredAssumptions D) leSpec
    (∀ w ∈ rep.tiedMinParamWinners,
      ∃ c ∈ pool, c.summary = w ∧ c.summary.survives = true ∧
        c.summary.consistent = true ∧
        (∀ t ∈ D.measuredTags, t ∈ c.supportedTags) ∧
        (∀ L ∈ D.limits, L.satisfiedBy (c.limitEval L)) ∧
        (if c.usesChi2 then
          (testedProj n_t n_f '' c.outcomeSet ∩
            chi2Ellipsoid M (chi2ThresholdRadius c.summary.testedDof α)).Nonempty
        else (testedProj n_t n_f '' c.outcomeSet ∩ confBox M 1).Nonempty) ∧
        (c.summary.isSaturated = true ∨ 0 < testedPredictionsOn n_t n_f id c.outcomeSet) ∧
        (∀ c' ∈ pool, c'.summary.survives = true →
          paramsOn id c.outcomeSet ≤ paramsOn id c'.outcomeSet)) ∧
    (∀ m, rep.minDials = some m → ∀ c ∈ pool, c.summary.survives = true →
      paramsOn id c.outcomeSet = m → c.summary ∈ rep.tiedMinParamWinners) ∧
    (n_f = 0 → rep.beatsStructureless = false →
      ∀ c ∈ pool, c.summary.survives = true →
        ¬ (testedParamsOn n_t n_f id c.outcomeSet < n_t)) := by
  dsimp only
  set surv := (pool.map (·.summary)).filter (·.survives)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    cases hmin : minDialsOf surv with
    | none => simp [runUnifiedOccamSelection, surv, hmin] at hw
    | some m =>
      simp only [runUnifiedOccamSelection, surv, hmin, List.mem_filter, beq_iff_eq] at hw
      obtain ⟨hwsurv, hwm⟩ := hw
      obtain ⟨c, hcPool, rfl⟩ := List.mem_map.mp hwsurv.1
      obtain ⟨hcons, hcov, hlim, hfit⟩ := (survives_iff_certified c).mp hwsurv.2
      have htp : testedPredictionsOn n_t n_f id c.outcomeSet = c.summary.testedDof := by
        have h := (futurePredictionsOn_eq_of_exact c.paramDim_eq c.testedParamDim_eq).1
        rw [h, UnifiedCandidateSummary.testedDof, c.obs_eq.1]
      refine ⟨c, hcPool, rfl, hwsurv.2, hcons, hcov, hlim, hfit, ?_, ?_⟩
      · by_cases h0 : c.summary.testedDof = 0
        · exact Or.inl (by simp [UnifiedCandidateSummary.isSaturated, h0])
        · exact Or.inr (by omega)
      · intro c' hc'Pool hc'surv
        have hc'mem : c'.summary ∈ surv :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c', hc'Pool, rfl⟩, hc'surv⟩
        rw [c.paramDim_eq, c'.paramDim_eq, hwm]
        exact (minDialsOf_spec hmin).1 c'.summary hc'mem
  · intro m hmin c hcPool hcsurv hdim
    simp only [runUnifiedOccamSelection] at hmin ⊢
    change minDialsOf surv = some m at hmin
    rw [hmin]
    exact List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hcPool, rfl⟩, hcsurv⟩,
        by simp [← c.paramDim_eq, hdim]⟩
  · intro hnf hbeats c hcPool hcsurv hlt
    have hcmem : c.summary ∈ surv :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hcPool, rfl⟩, hcsurv⟩
    cases hmin : minDialsOf surv with
    | none =>
      cases hs : surv with
      | nil => rw [hs] at hcmem; cases hcmem
      | cons _ _ => simp [hs, minDialsOf] at hmin
    | some m =>
      obtain ⟨hle, x, hxsurv, hxm⟩ := minDialsOf_spec hmin
      have hxs : x ∈ pool.map (·.summary) ∧ x.survives = true := List.mem_filter.mp hxsurv
      obtain ⟨cx, hcxPool, rfl⟩ := List.mem_map.mp hxs.1
      have hcdials : c.summary.dials < n_t := by
        have h1 : paramsOn id c.outcomeSet = testedParamsOn n_t n_f id c.outcomeSet := by
          subst hnf; unfold testedParamsOn paramsOn
          have htp : testedProj n_t 0 = id := funext fun _ => funext fun _ => rfl
          rw [Function.comp_id, htp]
        rw [← c.paramDim_eq, h1]; exact hlt
      have hm_lt : m < n_t := lt_of_le_of_lt (hle c.summary hcmem) hcdials
      have hcx_td : cx.summary.testedDials ≤ cx.summary.dials := by
        rw [← cx.testedParamDim_eq, ← cx.paramDim_eq]; exact testedParamsOn_le_paramsOn _ _ _ _
      have hwin : cx.summary ∈ (runUnifiedOccamSelection (pool.map (·.summary)) α
          (hasModelInferredInput D) (inferredAssumptions D) leSpec).tiedMinParamWinners := by
        simp only [runUnifiedOccamSelection, surv, hmin, List.mem_filter, beq_iff_eq]
        exact ⟨hxs, hxm⟩
      have hcx_obs := cx.obs_eq
      have htrue : (runUnifiedOccamSelection (pool.map (·.summary)) α
          (hasModelInferredInput D) (inferredAssumptions D) leSpec).beatsStructureless = true := by
        simp only [runUnifiedOccamSelection, List.any_eq_true, decide_eq_true_eq]
        refine ⟨cx.summary, ?_, ?_, ?_⟩
        · simpa [runUnifiedOccamSelection] using hwin
        · omega
        · unfold UnifiedCandidateSummary.testedDof; omega
      rw [hbeats] at htrue; cases htrue

theorem testedProj_zero_id {m : ℕ} : testedProj m 0 = id :=
  funext fun _ => funext fun _ => rfl

theorem testedParams_zero_eq {m : ℕ} (S : Set (Obs (m + 0))) :
    testedParamsOn m 0 id S = paramsOn id S := by
  unfold testedParamsOn; rw [testedProj_zero_id]; rfl

/-! ## 3. Benchmark A — Negative Headline on Gauge Couplings Alone -/

/-- PDG 2024 `(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` tagged as `modelInferred`, with LHC/LEP/Super-K limits. -/
def pdg2024GaugeTaggedDataset : TaggedMeasurement 3 where
  base := pdg2024GaugeRatMeasurement
  sigmaTh := ![3 / 10, 3 / 10, 3 / 10]
  sigmaTh_nonneg := by intro i; fin_cases i <;> norm_num
  tags := ![.alpha1GUTInv, .alpha2Inv, .alpha3Inv]
  provenance := fun _ => .modelInferred "Standard Model perturbative EW/QCD fit" "PDG 2024"
  limits := [lhcGluinoLimit, lepCharginoLimit, superKProtonLimit]

private lemma pdg2024GaugeTagged_meas_eq :
    pdg2024GaugeTaggedDataset.toMeasurementWithTh = pdg2024GaugeWithThMeas := by
  unfold TaggedMeasurement.toMeasurementWithTh pdg2024GaugeWithThMeas Measurement.withTheoryError
  congr 1; funext i; fin_cases i <;>
    simp [pdg2024GaugeTaggedDataset, pdg2024OneLoopTheoryErr, pdg2024GaugeMeas]

/-- Split-SUSY 1-loop beta coefficients `(9/2, -7/6, -5)` and floating-threshold map. -/
noncomputable def bSplitSUSY : Fin 3 → ℝ := ![9 / 2, -(7 / 6), -5]

noncomputable def gutFloatingSplitSUSY (x : Fin 3 → ℝ) : Obs 3 :=
  fun i => x 0 + bSplitSUSY i * x 1 + (bSM i - bSplitSUSY i) * x 2

noncomputable def gutFloatingSplitSUSYJac : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match j with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => bSplitSUSY i | ⟨2, _⟩ => bSM i - bSplitSUSY i

theorem floating_splitSusy_params_eq_three :
    paramsOn id (Set.range gutFloatingSplitSUSY) = 3 ∧
      pdg2024GaugeWithThMeas.mean ∈ Set.range gutFloatingSplitSUSY := by
  have hdet : gutFloatingSplitSUSYJac.det ≠ 0 := by
    have hd : gutFloatingSplitSUSYJac.det = -(92 / 15 : ℝ) := by
      rw [Matrix.det_fin_three]; simp [gutFloatingSplitSUSYJac, bSM, bSplitSUSY]; norm_num
    rw [hd]; norm_num
  have hmul : ∀ z, gutFloatingSplitSUSY z = gutFloatingSplitSUSYJac *ᵥ z := fun z => funext fun i => by
    simp [gutFloatingSplitSUSY, gutFloatingSplitSUSYJac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsurj : Function.Surjective gutFloatingSplitSUSY := fun w =>
    ⟨gutFloatingSplitSUSYJac⁻¹ *ᵥ w, by
      rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]⟩
  exact ⟨by unfold paramsOn; rw [Set.image_id, hsurj.range_eq]; exact paramDim_univ, hsurj _⟩

private lemma floating_mssm_mean_mem :
    pdg2024GaugeWithThMeas.mean ∈ Set.range gutFloatingMSUSY := by
  have hdet := gutFloatingMSUSYJac_det_ne_zero
  refine ⟨gutFloatingMSUSYJac⁻¹ *ᵥ pdg2024GaugeWithThMeas.mean, ?_⟩
  have hmul : ∀ z, gutFloatingMSUSY z = gutFloatingMSUSYJac *ᵥ z := fun z => funext fun i => by
    simp [gutFloatingMSUSY, gutFloatingMSUSYJac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

private def gaugeLimitWitness : OneSidedLimit → ℝ
  | L => if L.tag == .gluinoMassGeV then 2500
         else if L.tag == .charginoMassGeV then 500
         else if L.tag == .protonLifetimeYr then (10 ^ 35 : ℝ)
         else (L.bound : ℝ)

private lemma gaugeLimitWitness_ok :
    ∀ L ∈ pdg2024GaugeTaggedDataset.limits, L.satisfiedBy (gaugeLimitWitness L) := by
  intro L hL
  simp only [pdg2024GaugeTaggedDataset, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl <;>
    simp [gaugeLimitWitness, lhcGluinoLimit, lepCharginoLimit, superKProtonLimit,
      OneSidedLimit.satisfiedBy] <;> norm_num

def gaugeSupportedTags : List ObservableTag := [.alpha1GUTInv, .alpha2Inv, .alpha3Inv]

noncomputable def gaugeOnlyPool :
    List (CertifiedUnifiedCandidate 3 0 pdg2024GaugeTaggedDataset
      pdg2024GaugeTaggedDataset.toMeasurementWithTh .alpha3sigma) :=
  [mkStructurelessCandidate 3 0 _ _ .alpha3sigma true,
   { summary := ⟨"MSSM_floating_threshold", true, 3, 0, 3, 3, true, true, true, true, some 0, some 126⟩
     supportedTags := gaugeSupportedTags
     outcomeSet := Set.range gutFloatingMSUSY
     limitEval := gaugeLimitWitness
     usesChi2 := true
     obs_eq := ⟨rfl, rfl⟩
     paramDim_eq := by
       have h := (floating_msusy_zero_predictions (x := 0) (U := Set.univ) univ_mem).2.1
       simpa [paramsOn, Set.image_univ] using h
     testedParamDim_eq := by
       rw [testedParams_zero_eq]
       have h := (floating_msusy_zero_predictions (x := 0) (U := Set.univ) univ_mem).2.1
       simpa [paramsOn, Set.image_univ] using h
     covers_eq := by decide
     limits_iff := by simp only [true_iff]; exact gaugeLimitWitness_ok
     fits_iff := by
       simp only [↓reduceIte, true_iff, testedProj_zero_id, Set.image_id, pdg2024GaugeTagged_meas_eq]
       refine ⟨pdg2024GaugeWithThMeas.mean, floating_mssm_mean_mem, ?_⟩
       rw [mem_chi2Ellipsoid_thresholdRadius_iff, chi2_mean]
       exact_mod_cast chi2CritOfDof_nonneg _ _
     chi2_sound := fun q hq => by
       simp only [Option.some.injEq] at hq; subst hq
       exact ⟨pdg2024GaugeWithThMeas.mean, floating_mssm_mean_mem,
         by rw [testedProj_zero_id, id_eq, pdg2024GaugeTagged_meas_eq, chi2_mean]; norm_num,
         by exact_mod_cast chi2CritOfDof_nonneg _ _⟩ },
   { summary := ⟨"SplitSUSY_floating_threshold", true, 3, 0, 3, 3, true, true, true, true, some 0, some 30⟩
     supportedTags := gaugeSupportedTags
     outcomeSet := Set.range gutFloatingSplitSUSY
     limitEval := gaugeLimitWitness
     usesChi2 := true
     obs_eq := ⟨rfl, rfl⟩
     paramDim_eq := floating_splitSusy_params_eq_three.1
     testedParamDim_eq := by rw [testedParams_zero_eq]; exact floating_splitSusy_params_eq_three.1
     covers_eq := by decide
     limits_iff := by simp only [true_iff]; exact gaugeLimitWitness_ok
     fits_iff := by
       simp only [↓reduceIte, true_iff, testedProj_zero_id, Set.image_id, pdg2024GaugeTagged_meas_eq]
       refine ⟨pdg2024GaugeWithThMeas.mean, floating_splitSusy_params_eq_three.2, ?_⟩
       rw [mem_chi2Ellipsoid_thresholdRadius_iff, chi2_mean]
       exact_mod_cast chi2CritOfDof_nonneg _ _
     chi2_sound := fun q hq => by
       simp only [Option.some.injEq] at hq; subst hq
       exact ⟨pdg2024GaugeWithThMeas.mean, floating_splitSusy_params_eq_three.2,
         by rw [testedProj_zero_id, id_eq, pdg2024GaugeTagged_meas_eq, chi2_mean]; norm_num,
         by exact_mod_cast chi2CritOfDof_nonneg _ _⟩ },
   { summary := ⟨"SM_SU5_1loop", true, 3, 0, 2, 2, true, true, true, false, none, some 0⟩
     supportedTags := gaugeSupportedTags
     outcomeSet := Set.range (gut bSM)
     limitEval := gaugeLimitWitness
     usesChi2 := true
     obs_eq := ⟨rfl, rfl⟩
     paramDim_eq := by simpa [paramsOn, params] using gut_params bSM (by simp [bSM]; norm_num)
     testedParamDim_eq := by
       rw [testedParams_zero_eq]; simpa [paramsOn, params] using gut_params bSM (by simp [bSM]; norm_num)
     covers_eq := by decide
     limits_iff := by simp only [true_iff]; exact gaugeLimitWitness_ok
     fits_iff := by
       simp only [↓reduceIte, Bool.false_eq_true, false_iff, testedProj_zero_id, Set.image_id,
         pdg2024GaugeTagged_meas_eq, UnifiedCandidateSummary.testedDof]
       have hrad : chi2ThresholdRadius (3 - 2) .alpha3sigma = 3 := by
         unfold chi2ThresholdRadius chi2CritOfDof
         exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
       rw [hrad]
       have hdisj := sm_su5_disjoint_pdg2024_withTh_chi2
       rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at hdisj
       exact hdisj
     chi2_sound := fun _ h => by cases h }]

/-- **Benchmark A (Negative Headline on Gauge Couplings Alone):** with every threshold scale
counted honestly, NO model in `gaugeOnlyPool` beats `StructurelessBaseline 3 0`; all three
survivors tie at `testedParamsOn = 3, dof = 0, isSaturated = true`, and model-inferred
provenance is explicitly surfaced. -/
theorem gauge_only_floating_threshold_cannot_beat_structureless :
    let rep := runUnifiedOccamSelection (gaugeOnlyPool.map (·.summary)) .alpha3sigma
      (hasModelInferredInput pdg2024GaugeTaggedDataset)
      (inferredAssumptions pdg2024GaugeTaggedDataset) ⟨3, 3, 1, 1, 1, 1⟩
    rep.beatsStructureless = false ∧
      rep.hasModelInferredInput = true ∧
      rep.minDials = some 3 ∧
      rep.tiedMinParamWinners.map (·.name) =
        ["StructurelessBaseline", "MSSM_floating_threshold", "SplitSUSY_floating_threshold"] ∧
      (∀ w ∈ rep.tiedMinParamWinners, w.testedDials = 3 ∧ w.testedDof = 0 ∧ w.isSaturated = true) ∧
      (∀ c ∈ gaugeOnlyPool, c.summary.survives = true →
        ¬ (testedParamsOn 3 0 id c.outcomeSet < 3)) := by
  have hsound := (runUnifiedOccamSelection_sound gaugeOnlyPool ⟨3, 3, 1, 1, 1, 1⟩).2.2 rfl
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, hsound (by decide +kernel)⟩
  intro w hw
  have hw' : w ∈ (runUnifiedOccamSelection (gaugeOnlyPool.map (·.summary)) .alpha3sigma
      (hasModelInferredInput pdg2024GaugeTaggedDataset)
      (inferredAssumptions pdg2024GaugeTaggedDataset) ⟨3, 3, 1, 1, 1, 1⟩).tiedMinParamWinners := hw
  simp [runUnifiedOccamSelection, gaugeOnlyPool, mkStructurelessCandidate, minDialsOf,
    UnifiedCandidateSummary.survives, UnifiedCandidateSummary.testedDof,
    UnifiedCandidateSummary.isSaturated] at hw' ⊢
  rcases hw' with rfl | rfl | rfl <;> decide

/-- **Observable-Domain Refusal:** a gauge-only model is refused on any dataset containing
cosmological observables (`cmbNs` or `sumNuMassEv`). -/
theorem gauge_model_refused_on_cosmology_dataset :
    canScoreModel [.cmbNs, .sumNuMassEv] gaugeSupportedTags = false :=
  cannot_score_missing_observable (t := .cmbNs) (by simp) (by decide)

/-! ## 4. First-Class Direct-Readings-Only Run Mode & Dual-Run Report -/

/-- Named benchmark domain entry pairing a domain label with its `UnifiedOccamReport`. -/
structure DomainBenchmarkReport where
  domainName : String
  report : UnifiedOccamReport
  deriving DecidableEq, Repr

/-- Whether a domain report uses exclusively direct experimental readings (`rawDirect`). -/
def DomainBenchmarkReport.isDirectOnly (d : DomainBenchmarkReport) : Bool :=
  !d.report.hasModelInferredInput

theorem DomainBenchmarkReport.isDirectOnly_eq_allDirectReadings {n : ℕ}
    (name : String) (pool : List UnifiedCandidateSummary) (α : PreRegisteredAlpha)
    (D : TaggedMeasurement n) (leSpec : LookElsewhereSpec) :
    (DomainBenchmarkReport.mk name (runUnifiedOccamSelection pool α
      (hasModelInferredInput D) (inferredAssumptions D) leSpec)).isDirectOnly =
      D.allDirectReadings := by
  simp [DomainBenchmarkReport.isDirectOnly, runUnifiedOccamSelection,
    TaggedMeasurement.allDirectReadings_eq_not_hasModelInferred]

/-- Side-by-side dual-run report pairing the strict direct-readings-only run with the full run. -/
structure DualRunReport where
  directOnlyDomains : List DomainBenchmarkReport
  droppedInferredDomains : List DomainBenchmarkReport
  fullRunDomains : List DomainBenchmarkReport
  directOnlyWinners : List String
  fullRunWinners : List String
  deriving DecidableEq, Repr

/-- Filter a benchmark suite strictly to domains with zero `modelInferred` inputs. -/
def runDirectReadingsOnly (suite : List DomainBenchmarkReport) : List DomainBenchmarkReport :=
  suite.filter (·.isDirectOnly)

/-- First-class dual-run compiler mode partitioning `suite` into direct-readings-only vs full runs. -/
def runWithDirectOnlySplit (suite : List DomainBenchmarkReport) : DualRunReport :=
  let direct := runDirectReadingsOnly suite
  ⟨direct, suite.filter (fun d => d.report.hasModelInferredInput), suite,
    (direct.filter (·.report.beatsStructureless)).map (·.domainName),
    (suite.filter (·.report.beatsStructureless)).map (·.domainName)⟩

/-- **Direct-Readings-Only Exclusion Theorem:** no domain containing any `modelInferred` input
ever enters `runDirectReadingsOnly` or `(runWithDirectOnlySplit suite).directOnlyDomains`. -/
theorem direct_readings_only_excludes_model_inferred (suite : List DomainBenchmarkReport) :
    (∀ d ∈ runDirectReadingsOnly suite, d.report.hasModelInferredInput = false) ∧
    (∀ d ∈ (runWithDirectOnlySplit suite).directOnlyDomains, d.report.hasModelInferredInput = false) ∧
    (∀ d ∈ (runWithDirectOnlySplit suite).droppedInferredDomains, d.report.hasModelInferredInput = true) ∧
    (∀ d ∈ suite, d.report.hasModelInferredInput = true →
      d ∉ (runWithDirectOnlySplit suite).directOnlyDomains) := by
  have hdir : ∀ d ∈ runDirectReadingsOnly suite, d.report.hasModelInferredInput = false := fun d hd => by
    simp only [runDirectReadingsOnly, DomainBenchmarkReport.isDirectOnly, List.mem_filter,
      Bool.not_eq_true'] at hd; exact hd.2
  exact ⟨hdir, hdir, fun d hd => (List.mem_filter.mp hd).2, fun d _ hinf hmem => by
    have hf := hdir d hmem; rw [hinf] at hf; cases hf⟩

end EverythingIsALie.Foundations.Occam