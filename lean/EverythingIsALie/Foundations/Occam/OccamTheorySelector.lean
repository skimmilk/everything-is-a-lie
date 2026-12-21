/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.MeasurementUncertainty
import EverythingIsALie.Data.PDG2024

/-!
# Pure-Data Certified Occam's-Razor Theory Selector and PDG 2024 Benchmark

1. Pure-data summary `OccamCandidateSummary` (no `Prop` fields) with derived prediction counts,
   lexicographic Occam order (`occamBetter`), stable ranking (`occamRank`), and `occamSelect`.
2. `CertifiedOccamCandidate n_t n_f D τ` using the pre-registered covariance `χ²` ellipsoid
   `chi2Ellipsoid D τ` (`χ² ≤ τ²`) and geometric companion `confBox D τ`, plus soundness,
   optimality, exclusion completeness, and an `M = pool.length` look-elsewhere trials penalty.
3. Idealized PDG 2024 1-loop gauge-only benchmark with stated toy theory error `σ_th = 0.3`
   (which does NOT cover full 2-loop gauge shifts):
   - **Floating-`M_SUSY` collapse (`floating_msusy_zero_predictions`):** freeing `t_S` yields
     Jacobian rank 3 (`paramsOn = 3`, `testedPredictionsOn = 0`), failing to beat SM.
   - **Fixed-`M_SUSY = M_Z` toy benchmark (`fixed_msusy_benchmark_occam`):** `M_BSM = M_Z` is
     an idealized unphysical threshold contradicted by LEP/LHC direct searches (and dim-5
     proton decay is unmodeled here). Under this toy hypothesis and `σ_th = 0.3`, 1-loop SM
     `SU(5)` fails `χ² ≤ 9` while fixed-threshold MSSM fits with 2 dials and `volume = 0`.
   - **Negative completeness (`pdg2024_negative_completeness_and_fallback`):** when every
     2-parameter model is excluded, `occamSelect` returns `none` or falls back to 3-dial SM.
   For the unified provenance-tagged covariance-`χ²`, output-side `paramsOn`, floating-threshold
   pipeline with two-loop RG evolution, see `UnifiedOccamCompiler.lean` and
   `TwoLoopRGForwardMap.lean`.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Pure-Data Summary, Lexicographic Occam Order, Ranking, and Selection -/

/-- Pure-data summary of a candidate theory evaluated on `testedObs` measured and `futureObs`
unmeasured observables (no `Prop` fields, fully computable). -/
structure OccamCandidateSummary where
  name : String
  testedObs : ℕ
  futureObs : ℕ
  dials : ℕ
  testedDials : ℕ
  consistent : Bool
  fitsData : Bool
  chi2Bound : ℚ
  deriving DecidableEq, Repr

/-- Computable predictions: tested, future, and total. -/
def OccamCandidateSummary.testedPredictions (s : OccamCandidateSummary) : ℕ := s.testedObs - s.testedDials
def OccamCandidateSummary.futurePredictions (s : OccamCandidateSummary) : ℕ := s.futureObs - (s.dials - s.testedDials)
def OccamCandidateSummary.totalPredictions (s : OccamCandidateSummary) : ℕ := (s.testedObs + s.futureObs) - s.dials

/-- Strict lexicographic Occam preference: prefer fewer `dials`; tie-break by more
`testedPredictions`; then more `futurePredictions`; then smaller `chi2Bound`. -/
def occamBetter (a b : OccamCandidateSummary) : Bool :=
  if a.dials != b.dials then decide (a.dials < b.dials)
  else if a.testedPredictions != b.testedPredictions then
    decide (b.testedPredictions < a.testedPredictions)
  else if a.futurePredictions != b.futurePredictions then
    decide (b.futurePredictions < a.futurePredictions)
  else decide (a.chi2Bound < b.chi2Bound)

theorem occamBetter_eq_true_iff (a b : OccamCandidateSummary) :
    occamBetter a b = true ↔
      a.dials < b.dials ∨
      (a.dials = b.dials ∧ b.testedPredictions < a.testedPredictions) ∨
      (a.dials = b.dials ∧ a.testedPredictions = b.testedPredictions ∧
        b.futurePredictions < a.futurePredictions) ∨
      (a.dials = b.dials ∧ a.testedPredictions = b.testedPredictions ∧
        a.futurePredictions = b.futurePredictions ∧ a.chi2Bound < b.chi2Bound) := by
  unfold occamBetter
  by_cases h1 : a.dials = b.dials
  · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lt_irrefl, false_or, true_and]
    by_cases h2 : a.testedPredictions = b.testedPredictions
    · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lt_irrefl, false_or, true_and]
      by_cases h3 : a.futurePredictions = b.futurePredictions
      · simp [h3]
      · simp [bne_iff_ne.mpr h3, h3]
    · simp [bne_iff_ne.mpr h2, h2]
  · simp [bne_iff_ne.mpr h1, h1]

theorem occamBetter_irrefl (a : OccamCandidateSummary) : occamBetter a a = false := by
  rw [Bool.eq_false_iff, ne_eq, occamBetter_eq_true_iff]
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> exact lt_irrefl _ h

theorem occamBetter_asymm {a b : OccamCandidateSummary} (h : occamBetter a b = true) :
    occamBetter b a = false := by
  rw [occamBetter_eq_true_iff] at h
  rw [Bool.eq_false_iff, ne_eq, occamBetter_eq_true_iff]
  intro h'
  rcases h with h1 | ⟨e1, h2⟩ | ⟨e1, e2, h3⟩ | ⟨e1, e2, e3, h4⟩ <;>
  rcases h' with h1' | ⟨e1', h2'⟩ | ⟨e1', e2', h3'⟩ | ⟨e1', e2', e3', h4'⟩ <;>
  first | omega | linarith

theorem occamBetter_false_trans {a b c : OccamCandidateSummary}
    (hab : occamBetter b a = false) (hbc : occamBetter c b = false) :
    occamBetter c a = false := by
  by_contra hca
  have hca' := (occamBetter_eq_true_iff c a).mp (Bool.eq_true_of_not_eq_false hca)
  rw [Bool.eq_false_iff, ne_eq, occamBetter_eq_true_iff] at hab hbc
  have h1 : a.dials ≤ b.dials := by by_contra h; exact hab (Or.inl (by omega))
  have h2 : b.dials ≤ c.dials := by by_contra h; exact hbc (Or.inl (by omega))
  have hd : c.dials = a.dials ∧ a.dials = b.dials := by rcases hca' with h | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
  have ht1 : b.testedPredictions ≤ a.testedPredictions := by by_contra h; exact hab (Or.inr (Or.inl ⟨hd.2.symm, by omega⟩))
  have ht2 : c.testedPredictions ≤ b.testedPredictions := by by_contra h; exact hbc (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have ht : c.testedPredictions = a.testedPredictions ∧ a.testedPredictions = b.testedPredictions := by
    rcases hca' with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _, _⟩ <;> omega
  have hf1 : b.futurePredictions ≤ a.futurePredictions := by by_contra h; exact hab (Or.inr (Or.inr (Or.inl ⟨hd.2.symm, ht.2.symm, by omega⟩)))
  have hf2 : c.futurePredictions ≤ b.futurePredictions := by by_contra h; exact hbc (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  have hf : c.futurePredictions = a.futurePredictions ∧ a.futurePredictions = b.futurePredictions := by
    rcases hca' with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> omega
  have hc1 : a.chi2Bound ≤ b.chi2Bound := by by_contra h; exact hab (Or.inr (Or.inr (Or.inr ⟨hd.2.symm, ht.2.symm, hf.2.symm, not_le.mp h⟩)))
  have hc2 : b.chi2Bound ≤ c.chi2Bound := by by_contra h; exact hbc (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, not_le.mp h⟩)))
  rcases hca' with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> first | omega | linarith

theorem dials_le_of_occamBetter_false {a b : OccamCandidateSummary}
    (h : occamBetter b a = false) : a.dials ≤ b.dials := by
  by_contra hlt
  have hba : occamBetter b a = true := (occamBetter_eq_true_iff b a).mpr (Or.inl (by omega))
  rw [h] at hba; exact Bool.false_ne_true hba

/-- Filter to consistent, data-fitting candidates; stable-sort best first; pick head. -/
def occamSurvivors (pool : List OccamCandidateSummary) : List OccamCandidateSummary :=
  pool.filter fun s => s.consistent && s.fitsData

def occamInsert (x : OccamCandidateSummary) : List OccamCandidateSummary → List OccamCandidateSummary
  | [] => [x]
  | y :: ys => if !occamBetter y x then x :: y :: ys else y :: occamInsert x ys

def occamRank (pool : List OccamCandidateSummary) : List OccamCandidateSummary :=
  (occamSurvivors pool).foldr occamInsert []

def occamSelect (pool : List OccamCandidateSummary) : Option OccamCandidateSummary :=
  (occamRank pool).head?

theorem occamInsert_perm (x : OccamCandidateSummary) (l : List OccamCandidateSummary) :
    (occamInsert x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp [occamInsert]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem occamRank_perm (pool : List OccamCandidateSummary) :
    (occamRank pool).Perm (occamSurvivors pool) := by
  unfold occamRank
  induction occamSurvivors pool with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (occamInsert_perm x _).trans (ih.cons x)

theorem occamInsert_pairwise (x : OccamCandidateSummary) {l : List OccamCandidateSummary}
    (hl : l.Pairwise fun a b => occamBetter b a = false) :
    (occamInsert x l).Pairwise fun a b => occamBetter b a = false := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    dsimp [occamInsert]; cases hyx : occamBetter y x
    · simp only [Bool.not_false, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hyx
      · exact occamBetter_false_trans hyx (hy z hzy)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
      rw [(occamInsert_perm x ys).mem_iff] at hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact occamBetter_asymm hyx
      · exact hy z hzy

theorem occamRank_pairwise (pool : List OccamCandidateSummary) :
    (occamRank pool).Pairwise fun a b => occamBetter b a = false := by
  unfold occamRank
  induction occamSurvivors pool with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact occamInsert_pairwise x ih

theorem occamSelect_mem_and_optimal {pool : List OccamCandidateSummary}
    {w : OccamCandidateSummary} (hw : occamSelect pool = some w) :
    w ∈ occamSurvivors pool ∧ ∀ x ∈ occamSurvivors pool, occamBetter x w = false := by
  unfold occamSelect at hw
  cases hr : occamRank pool with
  | nil => rw [hr] at hw; cases hw
  | cons a rest =>
    rw [hr] at hw; cases hw
    have hperm := occamRank_perm pool; rw [hr] at hperm
    have hpw := occamRank_pairwise pool; rw [hr] at hpw
    rcases List.pairwise_cons.mp hpw with ⟨hhead, _⟩
    refine ⟨hperm.mem_iff.mp List.mem_cons_self, fun x hx => ?_⟩
    rcases List.mem_cons.mp (hperm.mem_iff.mpr hx) with rfl | hxr
    · exact occamBetter_irrefl _
    · exact hhead x hxr

theorem occamSelect_eq_none_iff (pool : List OccamCandidateSummary) :
    occamSelect pool = none ↔ occamSurvivors pool = [] := by
  unfold occamSelect; have hperm := occamRank_perm pool
  cases hr : occamRank pool with
  | nil => rw [hr] at hperm; simp [hperm.nil_eq]
  | cons a rest =>
    rw [hr] at hperm; simp only [List.head?_cons, reduceCtorEq, false_iff]
    intro hnil; rw [hnil] at hperm; exact List.cons_ne_nil a rest hperm.eq_nil

/-! ## 2. Certified Occam Candidates (`chi2Ellipsoid`), Optimality, and Trials Penalty -/

/-- A candidate theory certified against total-covariance measurement `D` at pre-registered
`χ²` threshold `τ` (`chi2Ellipsoid D τ = {y | chi2 D y ≤ τ²}`). -/
structure CertifiedOccamCandidate (n_t n_f : ℕ) (D : Measurement n_t) (τ : ℝ) where
  summary : OccamCandidateSummary
  outcomeSet : Set (Obs (n_t + n_f))
  obs_eq : summary.testedObs = n_t ∧ summary.futureObs = n_f
  paramDim_eq : paramsOn id outcomeSet = summary.dials
  testedParamDim_eq : testedParamsOn n_t n_f id outcomeSet = summary.testedDials
  fits_iff : summary.fitsData = true ↔ (testedProj n_t n_f '' outcomeSet ∩ chi2Ellipsoid D τ).Nonempty
  chi2_sound : summary.fitsData = true →
    ∃ y ∈ outcomeSet, testedProj n_t n_f y ∈ chi2Ellipsoid D τ ∧
      chi2 D (testedProj n_t n_f y) ≤ (summary.chi2Bound : ℝ)

/-- Geometric companion: any candidate fitting `chi2Ellipsoid D τ` (`0 ≤ τ`) also fits
the coordinate confidence box `confBox D τ`. -/
theorem CertifiedOccamCandidate.fits_confBox_of_fits {n_t n_f : ℕ} {D : Measurement n_t}
    {τ : ℝ} (hτ : 0 ≤ τ) (c : CertifiedOccamCandidate n_t n_f D τ)
    (hfit : c.summary.fitsData = true) :
    (testedProj n_t n_f '' c.outcomeSet ∩ confBox D τ).Nonempty :=
  let ⟨y, hyS, hyE⟩ := c.fits_iff.mp hfit
  ⟨y, hyS, chi2Ellipsoid_subset_confBox D hτ hyE⟩

/-- **Full lexicographic Occam optimality** of `occamSelect` on a certified candidate pool. -/
theorem occamSelect_lex_optimal {n_t n_f : ℕ} {D : Measurement n_t} {τ : ℝ}
    (pool : List (CertifiedOccamCandidate n_t n_f D τ)) {w : OccamCandidateSummary}
    (hw : occamSelect (pool.map (·.summary)) = some w) :
    ∃ c ∈ pool,
      c.summary = w ∧ c.summary.consistent = true ∧
      (testedProj n_t n_f '' c.outcomeSet ∩ chi2Ellipsoid D τ).Nonempty ∧
      (∀ c' ∈ pool, c'.summary.consistent = true →
        (testedProj n_t n_f '' c'.outcomeSet ∩ chi2Ellipsoid D τ).Nonempty →
        occamBetter c'.summary c.summary = false) := by
  obtain ⟨hmem, hopt⟩ := occamSelect_mem_and_optimal hw
  rw [occamSurvivors, List.mem_filter] at hmem
  obtain ⟨hmap, hflags⟩ := hmem; rw [Bool.and_eq_true] at hflags
  obtain ⟨c, hcPool, hcEq⟩ := List.mem_map.mp hmap
  refine ⟨c, hcPool, hcEq, hcEq ▸ hflags.1, c.fits_iff.mp (hcEq ▸ hflags.2), ?_⟩
  intro c' hc'Pool hcons' hfit'
  have hmem' : c'.summary ∈ occamSurvivors (pool.map (·.summary)) := by
    rw [occamSurvivors, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨c', hc'Pool, rfl⟩, by rw [hcons', c'.fits_iff.mpr hfit']; rfl⟩
  simpa [hcEq] using hopt c'.summary hmem'

/-- **Occam Soundness and Optimality Theorem:** any winner returned by `occamSelect` is
consistent, passes `chi2Ellipsoid D τ`, matches true output-side parameter and tested/future
prediction counts, and minimizes `paramsOn` over all consistent surviving candidates in `pool`. -/
theorem occamSelect_sound_and_optimal {n_t n_f : ℕ} {D : Measurement n_t} {τ : ℝ}
    (pool : List (CertifiedOccamCandidate n_t n_f D τ)) {w : OccamCandidateSummary}
    (hw : occamSelect (pool.map (·.summary)) = some w) :
    ∃ c ∈ pool,
      c.summary = w ∧ c.summary.consistent = true ∧
      (testedProj n_t n_f '' c.outcomeSet ∩ chi2Ellipsoid D τ).Nonempty ∧
      paramsOn id c.outcomeSet = w.dials ∧
      testedPredictionsOn n_t n_f id c.outcomeSet = w.testedPredictions ∧
      futurePredictionsOn n_t n_f id c.outcomeSet = w.futurePredictions ∧
      (∀ c' ∈ pool, c'.summary.consistent = true →
        (testedProj n_t n_f '' c'.outcomeSet ∩ chi2Ellipsoid D τ).Nonempty →
        paramsOn id c.outcomeSet ≤ paramsOn id c'.outcomeSet) := by
  obtain ⟨c, hcPool, hcEq, hcons, hfit, hlex⟩ := occamSelect_lex_optimal pool hw
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact c.paramDim_eq c.testedParamDim_eq
  refine ⟨c, hcPool, hcEq, hcons, hfit, hcEq ▸ c.paramDim_eq,
    by rw [htp, ← hcEq, OccamCandidateSummary.testedPredictions, c.obs_eq.1],
    by rw [hfp, ← hcEq, OccamCandidateSummary.futurePredictions, c.obs_eq.2],
    fun c' hc' hcons' hfit' => by
      rw [c.paramDim_eq, c'.paramDim_eq]
      exact dials_le_of_occamBetter_false (hlex c' hc' hcons' hfit')⟩

/-- **Exclusion Completeness Theorem:** `occamSelect` returns `none` iff every candidate in
`pool` is either inconsistent or disjoint from `chi2Ellipsoid D τ`. -/
theorem occamSelect_none_iff_all_excluded {n_t n_f : ℕ} {D : Measurement n_t} {τ : ℝ}
    (pool : List (CertifiedOccamCandidate n_t n_f D τ)) :
    occamSelect (pool.map (·.summary)) = none ↔
      ∀ c ∈ pool, c.summary.consistent = false ∨
        Disjoint (testedProj n_t n_f '' c.outcomeSet) (chi2Ellipsoid D τ) := by
  rw [occamSelect_eq_none_iff, occamSurvivors, List.filter_eq_nil_iff]
  constructor
  · intro hall c hc
    have hfalse := hall c.summary (List.mem_map.mpr ⟨c, hc, rfl⟩)
    cases hcons : c.summary.consistent
    · exact Or.inl rfl
    · right; rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne; have hfit := c.fits_iff.mpr hne; simp [hcons, hfit] at hfalse
  · intro hall s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    rcases hall c hc with hcons | hdisj
    · simp [hcons]
    · have hnotfit : c.summary.fitsData = false := by
        rw [Bool.eq_false_iff, ne_eq, c.fits_iff]
        rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at hdisj; exact hdisj
      simp [hnotfit]

/-- **Look-Elsewhere / Trials-Penalty Bound on a Certified Pool (`M = pool.length`):**
union-bound trials penalty `M * 2^n_t * ((K + 2) R / λ)^r * (τ / λ)^(n_t - r)` over all
candidates in `pool` under the `χ² < τ²` acceptance criterion. -/
theorem certified_pool_look_elsewhere_bound {n_t n_f r : ℕ} (hrn : r ≤ n_t)
    {D : Measurement n_t} {τ_fit lam R τ : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) (hR : 0 < R)
    {K : NNReal} (pool : List (CertifiedOccamCandidate n_t n_f D τ_fit))
    (g : CertifiedOccamCandidate n_t n_f D τ_fit → (Fin r → ℝ) → Obs n_t)
    (hcov : ∀ c ∈ pool, testedProj n_t n_f '' c.outcomeSet ⊆ g c '' Metric.closedBall x₀ R)
    (hlip : ∀ c ∈ pool, LipschitzOnWith K (whiten D ∘ g c) (Metric.closedBall x₀ R))
    (hτ : 0 < τ) (hτR : τ ≤ R) :
    volume (confBox D lam ∩
        ⋃ c ∈ pool, chi2Thickening D τ (testedProj n_t n_f '' c.outcomeSet)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal
        ((pool.length : ℝ) * 2 ^ n_t * (((K : ℝ) + 2) * R / lam) ^ r * (τ / lam) ^ (n_t - r)) := by
  have hsub : (⋃ c ∈ pool, chi2Thickening D τ (testedProj n_t n_f '' c.outcomeSet)) ⊆
      ⋃ f ∈ pool.map g, chi2Thickening D τ (f '' Metric.closedBall x₀ R) := by
    intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨c, hc, z, hz, hchi⟩
    exact Set.mem_iUnion₂.mpr ⟨g c, List.mem_map.mpr ⟨c, hc, rfl⟩, z, hcov c hc hz, hchi⟩
  rw [← List.length_map g]
  refine (ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_right _ hsub)) _).trans ?_
  exact menu_chi2_occam_box_fraction_le D hrn hlam x₀ hR (pool.map g)
    (fun f hf => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf; exact hlip c hc) hτ hτR

/-! ## 3. PDG 2024 1-Loop Gauge Benchmark with Theory Error and `M_SUSY` Threshold Audit -/

/-- PDG 2024 inverse gauge couplings `(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` at `M_Z`:
central values `(59.02, 29.59, 8.47)` and `1σ` experimental errors `(0.017, 0.014, 0.043)`. -/
def pdg2024GaugeRatMeasurement : RatMeasurement 3 where
  mean := ![5902 / 100, 2959 / 100, 847 / 100]
  sigma := ![17 / 1000, 14 / 1000, 43 / 1000]
  sigma_pos := by intro i; fin_cases i <;> norm_num

def pdg2024GaugeMeas : Measurement 3 := pdg2024GaugeRatMeasurement.toMeasurement

/-- Explicit stated 1-loop RG truncation theory error `σ_th = (0.3, 0.3, 0.3)` on
`(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)`, reflecting unmodeled 2-loop RG and threshold corrections. -/
noncomputable def pdg2024OneLoopTheoryErr : Fin 3 → ℝ := ![3 / 10, 3 / 10, 3 / 10]

/-- Combined PDG 2024 measurement + 1-loop RG truncation theory-error dataset
(`σ_tot_i² = σ_meas_i² + σ_th_i²`). -/
noncomputable def pdg2024GaugeWithThMeas : Measurement 3 :=
  pdg2024GaugeMeas.withTheoryError pdg2024OneLoopTheoryErr
    (by intro i; fin_cases i <;> dsimp [pdg2024OneLoopTheoryErr] <;> norm_num)

noncomputable def bSM : Fin 3 → ℝ := ![41 / 10, -19 / 6, -7]
noncomputable def bMSSM : Fin 3 → ℝ := ![33 / 5, 1, -3]

/-- One-loop MSSM `SU(5)` running with a **free** SUSY threshold scale `x 2 = ln(M_SUSY/M_Z)/(2π)`:
`α_i⁻¹(M_Z) = α_G⁻¹ + b_i^MSSM t_G + (b_i^SM - b_i^MSSM) t_S`. -/
noncomputable def gutFloatingMSUSY (x : Fin 3 → ℝ) : Obs 3 :=
  fun i => x 0 + bMSSM i * x 1 + (bSM i - bMSSM i) * x 2

noncomputable def gutFloatingMSUSYJac : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => bMSSM i | ⟨2, _⟩ => bSM i - bMSSM i

private lemma testedProj_zero_eq_id {m : ℕ} : testedProj m 0 = id :=
  funext fun _ => funext fun _ => rfl

private lemma testedParamsOn_zero_eq_paramsOn {m : ℕ} (S : Set (Obs (m + 0))) :
    testedParamsOn m 0 id S = paramsOn id S := by
  unfold testedParamsOn; rw [testedProj_zero_eq_id]; rfl

private lemma gutFloatingMSUSY_eq_mulVec (z : Fin 3 → ℝ) :
    gutFloatingMSUSY z = gutFloatingMSUSYJac *ᵥ z := by
  funext i
  simp [gutFloatingMSUSY, gutFloatingMSUSYJac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem gutFloatingMSUSYJac_det_ne_zero : gutFloatingMSUSYJac.det ≠ 0 := by
  have hdet : gutFloatingMSUSYJac.det = -(38 / 5 : ℝ) := by
    rw [Matrix.det_fin_three]; simp [gutFloatingMSUSYJac, bSM, bMSSM]; norm_num
  rw [hdet]; norm_num

/-- **No-Hidden-Threshold Theorem (`floating_msusy_zero_predictions`):** freeing the SUSY
threshold scale `t_S = ln(M_SUSY / M_Z) / (2π)` yields a nonsingular `3 × 3` Jacobian
(`det = -38/5 ≠ 0`, rank 3), so on ANY open physical domain `U ∈ 𝓝 x` the model has
`paramsOn = 3` and `testedPredictionsOn = 0` — it cannot beat unconstrained SM under Occam's razor. -/
theorem floating_msusy_zero_predictions {x : Fin 3 → ℝ} {U : Set (Fin 3 → ℝ)} (hU : U ∈ 𝓝 x) :
    Matrix.rank gutFloatingMSUSYJac = 3 ∧
      paramsOn gutFloatingMSUSY U = 3 ∧
      testedPredictionsOn 3 0 gutFloatingMSUSY U = 0 := by
  have hlin : gutFloatingMSUSY =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin gutFloatingMSUSYJac) :=
    funext gutFloatingMSUSY_eq_mulVec
  have hf : HasStrictFDerivAt gutFloatingMSUSY
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin gutFloatingMSUSYJac)) x := by
    rw [hlin]; exact (LinearMap.toContinuousLinearMap _).hasStrictFDerivAt
  have hrank : Matrix.rank gutFloatingMSUSYJac = 3 := by
    have hsurj : LinearMap.range (Matrix.mulVecLin gutFloatingMSUSYJac) = ⊤ := by
      rw [LinearMap.range_eq_top]; intro w
      refine ⟨gutFloatingMSUSYJac⁻¹ *ᵥ w, ?_⟩
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv gutFloatingMSUSYJac
        (isUnit_iff_ne_zero.mpr gutFloatingMSUSYJac_det_ne_zero)]
    rw [matrix_rank_eq_finrank_range_mulVecLin, hsurj, finrank_top, Module.finrank_fin_fun]
  have hpar_le : paramsOn gutFloatingMSUSY U ≤ 3 := paramDim_le _
  have hpar_ge : gutFloatingMSUSYJac.rank ≤ paramsOn gutFloatingMSUSY U := matrix_rank_le_paramsOn hf hU
  have hpar : paramsOn gutFloatingMSUSY U = 3 := by omega
  have hpred : testedPredictionsOn 3 0 gutFloatingMSUSY U = 0 := by
    unfold testedPredictionsOn predictionsOn
    have htp : paramsOn (testedProj 3 0 ∘ gutFloatingMSUSY) U = 3 := by
      rw [testedProj_zero_eq_id]; exact hpar
    omega
  exact ⟨hrank, hpar, hpred⟩

/-- Exact Cauchy-Schwarz lower bound: even WITH the stated `σ_th = 0.3` 1-loop theory error,
minimal 1-loop SM `SU(5)` has `χ² > 9` everywhere on `ℝ²` and is disjoint from
`chi2Ellipsoid pdg2024GaugeWithThMeas 3`. -/
theorem sm_su5_disjoint_pdg2024_withTh_chi2 :
    Disjoint (Set.range (gut bSM)) (chi2Ellipsoid pdg2024GaugeWithThMeas 3) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, ⟨x, rfl⟩, hchi⟩
  set u0 : ℝ := gut bSM x 0 - 5902 / 100
  set u1 : ℝ := gut bSM x 1 - 2959 / 100
  set u2 : ℝ := gut bSM x 2 - 847 / 100
  set v0 : ℝ := (17 / 1000 : ℝ) ^ 2 + (3 / 10) ^ 2
  set v1 : ℝ := (14 / 1000 : ℝ) ^ 2 + (3 / 10) ^ 2
  set v2 : ℝ := (43 / 1000 : ℝ) ^ 2 + (3 / 10) ^ 2
  have hv0 : 0 < v0 := by positivity
  have hv1 : 0 < v1 := by positivity
  have hv2 : 0 < v2 := by positivity
  have hsum : u0 ^ 2 / v0 + u1 ^ 2 / v1 + u2 ^ 2 / v2 ≤ 9 := by
    have hchi' : ∑ i : Fin 3, (gut bSM x i - pdg2024GaugeMeas.mean i) ^ 2 /
        (pdg2024GaugeMeas.sigma i ^ 2 + pdg2024OneLoopTheoryErr i ^ 2) ≤ (3 : ℝ) ^ 2 := by
      simpa [chi2Ellipsoid, pdg2024GaugeWithThMeas, chi2_withTheoryError] using hchi
    simp only [Fin.sum_univ_three, pdg2024GaugeMeas, RatMeasurement.toMeasurement,
      pdg2024GaugeRatMeasurement, pdg2024OneLoopTheoryErr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hchi'
    dsimp [u0, u1, u2, v0, v1, v2]; norm_num at hchi' ⊢; linarith
  have hlin : 115 * u0 - 333 * u1 + 218 * u2 = 121971 / 100 := by dsimp [u0, u1, u2, gut, bSM]; ring
  have hcs : (115 * u0 - 333 * u1 + 218 * u2) ^ 2 ≤
      (115 ^ 2 * v0 + 333 ^ 2 * v1 + 218 ^ 2 * v2) * (u0 ^ 2 / v0 + u1 ^ 2 / v1 + u2 ^ 2 / v2) := by
    have hid : (115 ^ 2 * v0 + 333 ^ 2 * v1 + 218 ^ 2 * v2) *
          (u0 ^ 2 / v0 + u1 ^ 2 / v1 + u2 ^ 2 / v2) - (115 * u0 - 333 * u1 + 218 * u2) ^ 2 =
        (115 * v0 * u1 + 333 * v1 * u0) ^ 2 / (v0 * v1) +
        (115 * v0 * u2 - 218 * v2 * u0) ^ 2 / (v0 * v2) +
        (-333 * v1 * u2 - 218 * v2 * u1) ^ 2 / (v1 * v2) := by
      field_simp [hv0.ne', hv1.ne', hv2.ne']; ring
    linarith [div_nonneg (sq_nonneg (115 * v0 * u1 + 333 * v1 * u0)) (mul_pos hv0 hv1).le,
      div_nonneg (sq_nonneg (115 * v0 * u2 - 218 * v2 * u0)) (mul_pos hv0 hv2).le,
      div_nonneg (sq_nonneg (-333 * v1 * u2 - 218 * v2 * u1)) (mul_pos hv1 hv2).le]
  have hbound : (121971 / 100 : ℝ) ^ 2 ≤ (115 ^ 2 * v0 + 333 ^ 2 * v1 + 218 ^ 2 * v2) * 9 := by
    rw [← hlin]; exact hcs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  dsimp [v0, v1, v2] at hbound; norm_num at hbound

/-- Explicit rational parameter witness `(α_G⁻¹, t) = (24.318, 5.259)` showing fixed-`M_SUSY = M_Z`
1-loop MSSM `SU(5)` fits `pdg2024GaugeWithThMeas` with `χ² ≤ 1/10 < 9`. -/
noncomputable def mssmWitness : Fin 2 → ℝ := ![24318 / 1000, 5259 / 1000]

theorem fixed_msusy_witness_fits_pdg2024_withTh :
    gut bMSSM mssmWitness ∈ chi2Ellipsoid pdg2024GaugeWithThMeas 3 ∧
      chi2 pdg2024GaugeWithThMeas (gut bMSSM mssmWitness) ≤ ((1 / 10 : ℚ) : ℝ) := by
  have hchi : chi2 pdg2024GaugeWithThMeas (gut bMSSM mssmWitness) ≤ ((1 / 10 : ℚ) : ℝ) := by
    rw [pdg2024GaugeWithThMeas, chi2_withTheoryError]
    simp [Fin.sum_univ_three, gut, bMSSM, mssmWitness, pdg2024GaugeMeas,
      RatMeasurement.toMeasurement, pdg2024GaugeRatMeasurement, pdg2024OneLoopTheoryErr]
    norm_num
  exact ⟨hchi.trans (by norm_num), hchi⟩

/-! ### Pure-Data Summaries and Certified Candidates on `pdg2024GaugeWithThMeas` (`τ = 3`) -/

def summarySMSU5 : OccamCandidateSummary :=
  ⟨"SM_SU5_1loop", 3, 0, 2, 2, true, false, 0⟩

/-- Fixed-`M_SUSY = M_Z` 1-loop MSSM `SU(5)` summary (explicit fixed-threshold hypothesis;
dim-5 proton-decay constraints on minimal SUSY `SU(5)` are not modeled in this gauge-only test). -/
def summaryFixedMSUSY : OccamCandidateSummary :=
  ⟨"MSSM_SU5_1loop_fixed_MSUSY_MZ", 3, 0, 2, 2, true, true, 1 / 10⟩

def summaryFixedMSUSYProtonExcluded : OccamCandidateSummary :=
  { summaryFixedMSUSY with name := "MSSM_SU5_1loop_dim5_excluded", consistent := false }

def summaryFloatingMSUSY : OccamCandidateSummary :=
  ⟨"MSSM_SU5_1loop_floating_MSUSY", 3, 0, 3, 3, true, true, 0⟩

def summaryUnconstrainedSM : OccamCandidateSummary :=
  ⟨"Unconstrained_SM", 3, 0, 3, 3, true, true, 0⟩

private noncomputable def mkGaugeCand (s : OccamCandidateSummary) (S : Set (Obs (3 + 0)))
    (hobs : s.testedObs = 3 ∧ s.futureObs = 0) (hd : s.testedDials = s.dials)
    (hpar : paramsOn id S = s.dials)
    (hfit : s.fitsData = true ↔ (S ∩ chi2Ellipsoid pdg2024GaugeWithThMeas 3).Nonempty)
    (hchi : s.fitsData = true → ∃ y ∈ S, y ∈ chi2Ellipsoid pdg2024GaugeWithThMeas 3 ∧
      chi2 pdg2024GaugeWithThMeas y ≤ (s.chi2Bound : ℝ)) :
    CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 where
  summary := s
  outcomeSet := S
  obs_eq := hobs
  paramDim_eq := hpar
  testedParamDim_eq := by rw [testedParamsOn_zero_eq_paramsOn, hd]; exact hpar
  fits_iff := by simpa [testedProj_zero_eq_id] using hfit
  chi2_sound := by simpa [testedProj_zero_eq_id] using hchi

noncomputable def candSMSU5 : CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 :=
  mkGaugeCand summarySMSU5 (Set.range (gut bSM)) ⟨rfl, rfl⟩ rfl
    (by simpa [paramsOn, params, summarySMSU5] using gut_params bSM (by simp [bSM]; norm_num))
    (by
      have hdisj := sm_su5_disjoint_pdg2024_withTh_chi2
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at hdisj
      simp [summarySMSU5, hdisj])
    (fun h => by cases h)

/-- Certified fixed-`M_SUSY = M_Z` 1-loop MSSM `SU(5)` candidate (gauge-only benchmark; dim-5
proton-decay constraints are not modeled here). -/
noncomputable def candFixedMSUSY : CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 :=
  mkGaugeCand summaryFixedMSUSY (Set.range (gut bMSSM)) ⟨rfl, rfl⟩ rfl
    (by simpa [paramsOn, params, summaryFixedMSUSY] using gut_params bMSSM (by simp [bMSSM]; norm_num))
    (by simp only [summaryFixedMSUSY, true_iff]
        exact ⟨gut bMSSM mssmWitness, ⟨mssmWitness, rfl⟩, fixed_msusy_witness_fits_pdg2024_withTh.1⟩)
    (fun _ => ⟨gut bMSSM mssmWitness, ⟨mssmWitness, rfl⟩, fixed_msusy_witness_fits_pdg2024_withTh⟩)

/-- Same fixed-`M_SUSY` outcome set with `consistent := false` representing external dim-5
proton-decay exclusion of minimal SUSY `SU(5)`. -/
noncomputable def candFixedMSUSYProtonExcluded :
    CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 :=
  { candFixedMSUSY with summary := summaryFixedMSUSYProtonExcluded }

private lemma pdg2024_mean_mem_range_floating :
    pdg2024GaugeWithThMeas.mean ∈ Set.range gutFloatingMSUSY := by
  refine ⟨gutFloatingMSUSYJac⁻¹ *ᵥ pdg2024GaugeWithThMeas.mean, ?_⟩
  rw [gutFloatingMSUSY_eq_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv gutFloatingMSUSYJac
      (isUnit_iff_ne_zero.mpr gutFloatingMSUSYJac_det_ne_zero), Matrix.one_mulVec]

noncomputable def candFloatingMSUSY : CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 :=
  mkGaugeCand summaryFloatingMSUSY (Set.range gutFloatingMSUSY) ⟨rfl, rfl⟩ rfl
    (by
      have h := (floating_msusy_zero_predictions (x := 0) (U := Set.univ) Filter.univ_mem).2.1
      simpa [paramsOn, Set.image_univ, summaryFloatingMSUSY] using h)
    (by simp only [summaryFloatingMSUSY, true_iff]
        exact ⟨pdg2024GaugeWithThMeas.mean, pdg2024_mean_mem_range_floating, mean_mem_chi2Ellipsoid _ 3⟩)
    (fun _ => ⟨pdg2024GaugeWithThMeas.mean, pdg2024_mean_mem_range_floating,
      mean_mem_chi2Ellipsoid _ 3, by simp [summaryFloatingMSUSY, chi2_mean]⟩)

noncomputable def candUnconstrainedSM : CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3 :=
  mkGaugeCand summaryUnconstrainedSM Set.univ ⟨rfl, rfl⟩ rfl
    (by simpa [paramsOn, summaryUnconstrainedSM] using (paramDim_univ (n := 3)))
    (by simp only [summaryUnconstrainedSM, true_iff]
        exact ⟨pdg2024GaugeWithThMeas.mean, Set.mem_univ _, mean_mem_chi2Ellipsoid _ 3⟩)
    (fun _ => ⟨pdg2024GaugeWithThMeas.mean, Set.mem_univ _, mean_mem_chi2Ellipsoid _ 3,
      by simp [summaryUnconstrainedSM, chi2_mean]⟩)

/-- **Fixed-`M_SUSY = M_Z` Gauge-Only Occam Benchmark:** with `M_SUSY = M_Z` explicitly fixed
and stated 1-loop theory error `σ_th = 0.3` (dim-5 proton-decay constraints not modeled here),
`occamSelect` rejects falsified 1-loop SM `SU(5)` (`χ² > 9`) and selects fixed-`M_SUSY` MSSM
`SU(5)` over both floating-`M_SUSY` (3 dials, 0 predictions) and unconstrained SM (3 dials, 0
predictions). Floating-`M_SUSY` does not beat unconstrained SM. -/
theorem fixed_msusy_benchmark_occam :
    let pool : List (CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3) :=
      [candSMSU5, candFixedMSUSY, candFloatingMSUSY, candUnconstrainedSM]
    occamSelect (pool.map (·.summary)) = some candFixedMSUSY.summary ∧
      Disjoint (testedProj 3 0 '' candSMSU5.outcomeSet) (chi2Ellipsoid pdg2024GaugeWithThMeas 3) ∧
      (testedProj 3 0 '' candFixedMSUSY.outcomeSet ∩
        chi2Ellipsoid pdg2024GaugeWithThMeas 3).Nonempty ∧
      paramsOn id candFixedMSUSY.outcomeSet < paramsOn id candUnconstrainedSM.outcomeSet ∧
      paramsOn id candFloatingMSUSY.outcomeSet = paramsOn id candUnconstrainedSM.outcomeSet ∧
      occamBetter summaryFloatingMSUSY summaryUnconstrainedSM = false ∧
      volume candFixedMSUSY.outcomeSet = 0 := by
  intro pool
  refine ⟨rfl, ?_, candFixedMSUSY.fits_iff.mp rfl, ?_, ?_, rfl, ?_⟩
  · rw [testedProj_zero_eq_id, Set.image_id]; exact sm_su5_disjoint_pdg2024_withTh_chi2
  · rw [candFixedMSUSY.paramDim_eq, candUnconstrainedSM.paramDim_eq]; decide
  · rw [candFloatingMSUSY.paramDim_eq, candUnconstrainedSM.paramDim_eq]; rfl
  · exact volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using
      (show paramsOn id candFixedMSUSY.outcomeSet < 3 by rw [candFixedMSUSY.paramDim_eq]; decide))

/-- **Negative Completeness and Fallback Benchmarks:**
1. On `[SM_SU5, MSSM_dim5_excluded]` (every 2-parameter model excluded), `occamSelect` returns `none`.
2. On `[SM_SU5, MSSM_dim5_excluded, Unconstrained_SM]`, `occamSelect` falls back to 3-dial SM.
3. On `[SM_SU5, Unconstrained_SM, Floating_MSUSY]`, `occamSelect` keeps `Unconstrained_SM`. -/
theorem pdg2024_negative_completeness_and_fallback :
    let poolAllExcluded : List (CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3) :=
      [candSMSU5, candFixedMSUSYProtonExcluded]
    let poolFallback : List (CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3) :=
      [candSMSU5, candFixedMSUSYProtonExcluded, candUnconstrainedSM]
    let poolFloatVsSM : List (CertifiedOccamCandidate 3 0 pdg2024GaugeWithThMeas 3) :=
      [candSMSU5, candUnconstrainedSM, candFloatingMSUSY]
    occamSelect (poolAllExcluded.map (·.summary)) = none ∧
      occamSelect (poolFallback.map (·.summary)) = some candUnconstrainedSM.summary ∧
      occamSelect (poolFloatVsSM.map (·.summary)) = some candUnconstrainedSM.summary :=
  ⟨rfl, rfl, rfl⟩

end EverythingIsALie.Foundations.Occam