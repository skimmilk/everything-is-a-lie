/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.HEPDataSMEFTOccamRun

/-!
# Exact Quadratic Profile-`χ²` Engine for One-Parameter HEPData SMEFT UV Completions

Constructs an exact rational quadratic profile-`χ²` framework linking the linearized tree-level
SMEFT forward maps of `HEPDataSMEFTForwardMaps` directly to the published correlated `L D Lᵀ`
and rare-flavor datasets of `HEPDataColliderDatasets`:

1. **Pure-Data Quadratic Profile (`RatQuadProfile`):** represents `χ²(θ) = a θ² + 2 b θ + c`
   with exact rational `(a, b, c)`, providing completing-the-square identities, unique global
   unconstrained (`ℝ`) and physical half-line (`[0, ∞)`) minima, analytic exclusion equivalence,
   monotonicity exclusion lemmas, convexity allowed-interval lemmas, and rational-bracket helpers.
2. **Real & Rational `Obs 9` / `Z`-Pole `χ²` Bridge:** defines `jointObs9Chi2Real` and
   `zPoleDiagChi2Real` matching `jointObs9Chi2` and `zPoleDiagChi2` under `Rat.cast`, and
   proves exact quadratic identities `obs9QuadProfile_evalR_eq` and `zPoleQuadProfile_evalR_eq`.
3. **Exact UV Family Factorizations:** proves that all four 1-parameter UV completions
   (`Singlet` minimal & full 3-input, `Triplet` for arbitrary quartic `λ`, `ZPrime`, and
   `LeptoquarkS3`) evaluate identically to `RatQuadProfile.evalR` across all real parameters.
-/

open Matrix
open scoped Matrix

namespace EverythingIsALie.Occam
open EverythingIsALie.Parameters
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Pure-Data Exact Rational Quadratic Profile Engine -/

/-- Pure-data exact rational quadratic `χ²` profile `χ²(θ) = a θ² + 2 b θ + c`. -/
structure RatQuadProfile where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq, Repr

def RatQuadProfile.evalQ (q : RatQuadProfile) (θ : ℚ) : ℚ := q.a * θ ^ 2 + 2 * q.b * θ + q.c
noncomputable def RatQuadProfile.evalR (q : RatQuadProfile) (θ : ℝ) : ℝ :=
  (q.a : ℝ) * θ ^ 2 + 2 * (q.b : ℝ) * θ + (q.c : ℝ)
def RatQuadProfile.add (p q : RatQuadProfile) : RatQuadProfile := ⟨p.a + q.a, p.b + q.b, p.c + q.c⟩
def RatQuadProfile.bestFitUncQ (q : RatQuadProfile) : ℚ := -q.b / q.a
def RatQuadProfile.minChi2UncQ (q : RatQuadProfile) : ℚ := q.c - q.b ^ 2 / q.a
def RatQuadProfile.deltaChi2UncQ (q : RatQuadProfile) : ℚ := q.b ^ 2 / q.a
def RatQuadProfile.bestFitPhysQ (q : RatQuadProfile) : ℚ := max 0 (-q.b / q.a)
def RatQuadProfile.minChi2PhysQ (q : RatQuadProfile) : ℚ := q.evalQ q.bestFitPhysQ
def RatQuadProfile.deltaChi2PhysQ (q : RatQuadProfile) : ℚ := q.c - q.minChi2PhysQ

theorem RatQuadProfile.evalQ_cast (q : RatQuadProfile) (θ : ℚ) :
    (q.evalQ θ : ℝ) = q.evalR (θ : ℝ) := by
  unfold RatQuadProfile.evalQ RatQuadProfile.evalR; push_cast; ring

theorem RatQuadProfile.evalR_zero (q : RatQuadProfile) : q.evalR 0 = (q.c : ℝ) := by
  unfold RatQuadProfile.evalR; ring

theorem RatQuadProfile.add_evalR (p q : RatQuadProfile) (θ : ℝ) :
    (p.add q).evalR θ = p.evalR θ + q.evalR θ := by
  unfold RatQuadProfile.add RatQuadProfile.evalR; push_cast; ring

theorem RatQuadProfile.evalR_eq_complete_square (q : RatQuadProfile) (ha : q.a ≠ 0) (θ : ℝ) :
    q.evalR θ = (q.a : ℝ) * (θ - (q.bestFitUncQ : ℝ)) ^ 2 + (q.minChi2UncQ : ℝ) := by
  have haR : (q.a : ℝ) ≠ 0 := by exact_mod_cast ha
  unfold RatQuadProfile.evalR RatQuadProfile.bestFitUncQ RatQuadProfile.minChi2UncQ
  push_cast; field_simp [haR]; ring

theorem RatQuadProfile.evalR_at_bestFitUnc (q : RatQuadProfile) (ha : q.a ≠ 0) :
    q.evalR (q.bestFitUncQ : ℝ) = (q.minChi2UncQ : ℝ) := by
  rw [q.evalR_eq_complete_square ha]; ring

theorem RatQuadProfile.evalQ_at_bestFitUnc (q : RatQuadProfile) (ha : q.a ≠ 0) :
    q.evalQ q.bestFitUncQ = q.minChi2UncQ := by
  apply Rat.cast_injective (α := ℝ); rw [q.evalQ_cast, q.evalR_at_bestFitUnc ha]

theorem RatQuadProfile.evalR_ge_minChi2Unc (q : RatQuadProfile) (ha : 0 < q.a) (θ : ℝ) :
    (q.minChi2UncQ : ℝ) ≤ q.evalR θ := by
  rw [q.evalR_eq_complete_square ha.ne']
  have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
  nlinarith [sq_nonneg (θ - (q.bestFitUncQ : ℝ))]

theorem RatQuadProfile.evalR_eq_minChi2Unc_iff (q : RatQuadProfile) (ha : 0 < q.a) (θ : ℝ) :
    q.evalR θ = (q.minChi2UncQ : ℝ) ↔ θ = (q.bestFitUncQ : ℝ) := by
  rw [q.evalR_eq_complete_square ha.ne']
  have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
  exact ⟨fun h => by linarith [sq_eq_zero_iff.mp (by nlinarith : (θ - (q.bestFitUncQ : ℝ)) ^ 2 = 0)],
    fun h => by rw [h]; ring⟩

theorem RatQuadProfile.deltaChi2Unc_eq (q : RatQuadProfile) (ha : q.a ≠ 0) :
    q.evalR 0 - q.evalR (q.bestFitUncQ : ℝ) = (q.deltaChi2UncQ : ℝ) := by
  rw [q.evalR_zero, q.evalR_at_bestFitUnc ha]
  unfold RatQuadProfile.minChi2UncQ RatQuadProfile.deltaChi2UncQ; push_cast; ring

theorem RatQuadProfile.bestFitPhysQ_nonneg (q : RatQuadProfile) : 0 ≤ q.bestFitPhysQ :=
  le_max_left 0 _

theorem RatQuadProfile.evalR_at_bestFitPhys (q : RatQuadProfile) :
    q.evalR (q.bestFitPhysQ : ℝ) = (q.minChi2PhysQ : ℝ) := by rw [← q.evalQ_cast]; rfl

theorem RatQuadProfile.bestFitPhys_eq_zero_of_nonneg (q : RatQuadProfile) (ha : 0 < q.a)
    (hb : 0 ≤ q.b) :
    q.bestFitPhysQ = 0 ∧ q.minChi2PhysQ = q.c ∧ q.deltaChi2PhysQ = 0 := by
  have hbf : q.bestFitPhysQ = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ha.le)
  have hmin : q.minChi2PhysQ = q.c := by
    unfold RatQuadProfile.minChi2PhysQ; rw [hbf]; simp [RatQuadProfile.evalQ]
  exact ⟨hbf, hmin, by unfold RatQuadProfile.deltaChi2PhysQ; rw [hmin]; ring⟩

theorem RatQuadProfile.bestFitPhys_eq_unc_of_neg (q : RatQuadProfile) (ha : 0 < q.a)
    (hb : q.b < 0) :
    q.bestFitPhysQ = q.bestFitUncQ ∧
      q.minChi2PhysQ = q.minChi2UncQ ∧
      q.deltaChi2PhysQ = q.deltaChi2UncQ := by
  have hbf : q.bestFitPhysQ = q.bestFitUncQ := max_eq_right (div_pos (neg_pos.mpr hb) ha).le
  have hmin : q.minChi2PhysQ = q.minChi2UncQ := by
    unfold RatQuadProfile.minChi2PhysQ; rw [hbf]; exact q.evalQ_at_bestFitUnc ha.ne'
  refine ⟨hbf, hmin, ?_⟩
  unfold RatQuadProfile.deltaChi2PhysQ RatQuadProfile.deltaChi2UncQ
  rw [hmin]; unfold RatQuadProfile.minChi2UncQ; ring

theorem RatQuadProfile.evalR_ge_minChi2Phys (q : RatQuadProfile) (ha : 0 < q.a)
    {θ : ℝ} (hθ : 0 ≤ θ) : (q.minChi2PhysQ : ℝ) ≤ q.evalR θ := by
  by_cases hb : 0 ≤ q.b
  · rw [(q.bestFitPhys_eq_zero_of_nonneg ha hb).2.1]
    have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ q.b := by exact_mod_cast hb
    unfold RatQuadProfile.evalR; nlinarith [sq_nonneg θ]
  · rw [(q.bestFitPhys_eq_unc_of_neg ha (lt_of_not_ge hb)).2.1]
    exact q.evalR_ge_minChi2Unc ha θ

theorem RatQuadProfile.evalR_eq_minChi2Phys_iff (q : RatQuadProfile) (ha : 0 < q.a)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    q.evalR θ = (q.minChi2PhysQ : ℝ) ↔ θ = (q.bestFitPhysQ : ℝ) := by
  by_cases hb : 0 ≤ q.b
  · obtain ⟨hbf, hmin, _⟩ := q.bestFitPhys_eq_zero_of_nonneg ha hb
    rw [hbf, hmin]
    have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ q.b := by exact_mod_cast hb
    unfold RatQuadProfile.evalR; push_cast
    exact ⟨fun h => sq_eq_zero_iff.mp (by nlinarith [sq_nonneg θ] : θ ^ 2 = 0),
      fun h => by rw [h]; ring⟩
  · obtain ⟨hbf, hmin, _⟩ := q.bestFitPhys_eq_unc_of_neg ha (lt_of_not_ge hb)
    rw [hbf, hmin]; exact q.evalR_eq_minChi2Unc_iff ha θ

theorem RatQuadProfile.crit_lt_evalR_iff (q : RatQuadProfile) (ha : 0 < q.a) (crit θ : ℝ) :
    crit < q.evalR θ ↔ (crit - (q.minChi2UncQ : ℝ)) / (q.a : ℝ) < (θ - (q.bestFitUncQ : ℝ)) ^ 2 := by
  have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
  rw [q.evalR_eq_complete_square ha.ne', div_lt_iff₀ haR]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem RatQuadProfile.evalR_gt_of_ge_right (q : RatQuadProfile) (ha : 0 < q.a)
    {crit θ₀ θ : ℝ} (h₀ : (q.bestFitUncQ : ℝ) ≤ θ₀) (hcrit : crit < q.evalR θ₀) (hθ : θ₀ ≤ θ) :
    crit < q.evalR θ := by
  have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
  have hsq : (θ₀ - (q.bestFitUncQ : ℝ)) ^ 2 ≤ (θ - (q.bestFitUncQ : ℝ)) ^ 2 := by nlinarith
  rw [q.evalR_eq_complete_square ha.ne'] at hcrit ⊢; nlinarith

theorem RatQuadProfile.evalR_gt_of_le_left (q : RatQuadProfile) (ha : 0 < q.a)
    {crit θ₀ θ : ℝ} (h₀ : θ₀ ≤ (q.bestFitUncQ : ℝ)) (hcrit : crit < q.evalR θ₀) (hθ : θ ≤ θ₀) :
    crit < q.evalR θ := by
  have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
  have hsq : (θ₀ - (q.bestFitUncQ : ℝ)) ^ 2 ≤ (θ - (q.bestFitUncQ : ℝ)) ^ 2 := by nlinarith
  rw [q.evalR_eq_complete_square ha.ne'] at hcrit ⊢; nlinarith

theorem RatQuadProfile.evalR_lt_on_interval (q : RatQuadProfile) (ha : 0 < q.a)
    {crit θ₁ θ₂ θ : ℝ} (h1 : q.evalR θ₁ < crit) (h2 : q.evalR θ₂ < crit)
    (hlo : θ₁ ≤ θ) (hhi : θ ≤ θ₂) : q.evalR θ < crit := by
  by_cases heq : θ₁ = θ₂
  · rwa [le_antisymm (hhi.trans heq.symm.le) hlo]
  · have hlt : θ₁ < θ₂ := lt_of_le_of_ne (hlo.trans hhi) heq
    have haR : (0 : ℝ) < q.a := by exact_mod_cast ha
    have hid : (θ₂ - θ₁) * q.evalR θ + (q.a : ℝ) * (θ₂ - θ₁) * (θ - θ₁) * (θ₂ - θ) =
        (θ₂ - θ) * q.evalR θ₁ + (θ - θ₁) * q.evalR θ₂ := by unfold RatQuadProfile.evalR; ring
    have hnn : 0 ≤ (q.a : ℝ) * (θ₂ - θ₁) * (θ - θ₁) * (θ₂ - θ) := by
      have h1' : 0 ≤ θ₂ - θ₁ := sub_nonneg.mpr hlt.le
      have h2' : 0 ≤ θ - θ₁ := sub_nonneg.mpr hlo
      have h3' : 0 ≤ θ₂ - θ := sub_nonneg.mpr hhi
      positivity
    let m := max (q.evalR θ₁) (q.evalR θ₂)
    have hm_lt : m < crit := max_lt h1 h2
    have hle1 : q.evalR θ₁ ≤ m := le_max_left _ _
    have hle2 : q.evalR θ₂ ≤ m := le_max_right _ _
    have hmul : (θ₂ - θ₁) * q.evalR θ ≤ (θ₂ - θ₁) * m := by nlinarith
    have hltm : (θ₂ - θ₁) * m < (θ₂ - θ₁) * crit := by nlinarith
    nlinarith

/-- Rational-bracket bounds for `bestFitPhysQ`, `deltaChi2PhysQ`, and `minChi2PhysQ` when `b < 0`. -/
theorem quad_neg_b_bounds {q : RatQuadProfile} {alo ahi blo bhi clo chi : ℚ}
    (ha0 : 0 < alo) (ha1 : alo < q.a) (ha2 : q.a < ahi)
    (hb1 : blo < q.b) (hb2 : q.b < bhi) (hb0 : bhi ≤ 0)
    (hc1 : clo < q.c) (hc2 : q.c < chi) :
    (-bhi / ahi < q.bestFitPhysQ ∧ q.bestFitPhysQ < -blo / alo) ∧
    (bhi ^ 2 / ahi < q.deltaChi2PhysQ ∧ q.deltaChi2PhysQ < blo ^ 2 / alo) ∧
    (clo - blo ^ 2 / alo < q.minChi2PhysQ ∧ q.minChi2PhysQ < chi - bhi ^ 2 / ahi) ∧
    (q.bestFitPhysQ = q.bestFitUncQ ∧ q.minChi2PhysQ = q.minChi2UncQ ∧
      q.deltaChi2PhysQ = q.deltaChi2UncQ) := by
  have haPos : 0 < q.a := ha0.trans ha1
  have hahi : 0 < ahi := haPos.trans ha2
  obtain ⟨hbf, hmin, hd⟩ := q.bestFitPhys_eq_unc_of_neg haPos (lt_of_lt_of_le hb2 hb0)
  have hsq1 : bhi ^ 2 < q.b ^ 2 := by nlinarith
  have hsq2 : q.b ^ 2 < blo ^ 2 := by nlinarith
  have h1 : -bhi / ahi < q.bestFitUncQ := by
    unfold RatQuadProfile.bestFitUncQ; rw [div_lt_div_iff₀ hahi haPos]; nlinarith
  have h2 : q.bestFitUncQ < -blo / alo := by
    unfold RatQuadProfile.bestFitUncQ; rw [div_lt_div_iff₀ haPos ha0]; nlinarith
  have h3 : bhi ^ 2 / ahi < q.deltaChi2UncQ := by
    unfold RatQuadProfile.deltaChi2UncQ; rw [div_lt_div_iff₀ hahi haPos]; nlinarith
  have h4 : q.deltaChi2UncQ < blo ^ 2 / alo := by
    unfold RatQuadProfile.deltaChi2UncQ; rw [div_lt_div_iff₀ haPos ha0]; nlinarith
  have hmin_eq : q.minChi2UncQ = q.c - q.deltaChi2UncQ := rfl
  exact ⟨⟨hbf ▸ h1, hbf ▸ h2⟩, ⟨hd ▸ h3, hd ▸ h4⟩,
    ⟨by rw [hmin, hmin_eq]; linarith, by rw [hmin, hmin_eq]; linarith⟩, ⟨hbf, hmin, hd⟩⟩

/-- Rational-bracket half-line partition: `[0, θA]` allowed (`χ² < crit`) and `[θE, ∞)` excluded. -/
theorem quad_right_partition {q : RatQuadProfile} {alo ahi blo bhi clo chi crit θA θE : ℚ}
    (ha0 : 0 < alo) (ha1 : alo < q.a) (ha2 : q.a < ahi)
    (hb1 : blo < q.b) (hb2 : q.b < bhi) (hc1 : clo < q.c) (hc2 : q.c < chi)
    (hθA : 0 ≤ θA) (hθE : 0 ≤ θE) (hUnc : -blo ≤ alo * θE) (h0 : chi < crit)
    (hA : ahi * θA ^ 2 + 2 * bhi * θA + chi < crit)
    (hE : crit < alo * θE ^ 2 + 2 * blo * θE + clo) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ (θA : ℝ) → q.evalR θ < (crit : ℝ)) ∧
    (∀ θ : ℝ, (θE : ℝ) ≤ θ → (crit : ℝ) < q.evalR θ) := by
  have haPos : 0 < q.a := ha0.trans ha1
  have h0lt : q.evalR 0 < (crit : ℝ) := by rw [q.evalR_zero]; exact_mod_cast (hc2.trans h0)
  have hAlt : q.evalR (θA : ℝ) < (crit : ℝ) := by
    rw [← q.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ; nlinarith [sq_nonneg θA] : q.evalQ θA < crit)
  have hEgt : (crit : ℝ) < q.evalR (θE : ℝ) := by
    rw [← q.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ; nlinarith [sq_nonneg θE] : crit < q.evalQ θE)
  have hUncLe : (q.bestFitUncQ : ℝ) ≤ (θE : ℝ) := by
    exact_mod_cast (by unfold RatQuadProfile.bestFitUncQ; rw [div_le_iff₀ haPos]; nlinarith :
      q.bestFitUncQ ≤ θE)
  exact ⟨fun θ hlo hhi => q.evalR_lt_on_interval haPos h0lt hAlt hlo hhi,
    fun θ hθ => q.evalR_gt_of_ge_right haPos hUncLe hEgt hθ⟩

/-! ## 2. Real & Rational `Obs 9` and `Z`-Pole `χ²` Bridge to `RatQuadProfile` -/

noncomputable def rareChi2Real (R : RareRadiativeDataset) (pred : ℝ) : ℝ :=
  (pred - (R.expMean : ℝ)) ^ 2 / ((R.expSigma : ℝ) ^ 2 + (R.smTheorySigma : ℝ) ^ 2)

noncomputable def jointObs9Chi2Real (y : Obs 9) : ℝ :=
  lhcRun2HiggsCouplingCov.toCovMeasurement.chi2Cov ![y 0, y 1, y 2, y 3, y 4] +
    rareChi2Real pdg2024WMass (y 5) +
    rareChi2Real hflavRareFlavor2024.bsToMuMu (y 6) +
    rareChi2Real hflavRareFlavor2024.bToXsGamma (y 7) +
    rareChi2Real hflavRareFlavor2024.deltaMBs (y 8)

noncomputable def zPoleDiagChi2Real (y : Obs 5) : ℝ :=
  lepSldEWPrecision2006.toCovMeasurement.chi2Cov y

theorem rareChi2Real_cast (R : RareRadiativeDataset) (pred : ℚ) :
    (R.chi2WithTheory pred : ℝ) = rareChi2Real R (pred : ℝ) := by
  unfold RareRadiativeDataset.chi2WithTheory rareChi2Real; push_cast; rfl

theorem jointObs9Chi2_cast_eq_real (e : HEPDataSMEFTEntry) :
    (jointObs9Chi2 e : ℝ) = jointObs9Chi2Real (fun i => (e.obs9Pred i : ℝ)) := by
  unfold jointObs9Chi2 higgsChi2 wMassChi2 rareFlavorChi2 RareFlavorBundle.totalChi2WithTheory
    jointObs9Chi2Real
  push_cast
  rw [lhcRun2HiggsCouplingCov.ratChi2Cov_cast_eq_chi2Cov, rareChi2Real_cast, rareChi2Real_cast,
    rareChi2Real_cast, rareChi2Real_cast]
  have hvec : (fun i : Fin 5 => (e.higgsPred i : ℝ)) =
      ![(e.obs9Pred 0 : ℝ), (e.obs9Pred 1 : ℝ), (e.obs9Pred 2 : ℝ), (e.obs9Pred 3 : ℝ),
        (e.obs9Pred 4 : ℝ)] := by funext i; fin_cases i <;> rfl
  rw [hvec]; ring

theorem zPoleDiagChi2_cast_eq_real (e : HEPDataSMEFTEntry) :
    (zPoleDiagChi2 e : ℝ) = zPoleDiagChi2Real (fun i => (e.zPolePred i : ℝ)) :=
  lepSldEWPrecision2006.ratChi2Cov_cast_eq_chi2Cov e.zPolePred

def covQuadProfile {n : ℕ} (D : RatCovDataset n) (y₀ w : Fin n → ℚ) : RatQuadProfile :=
  let u₀ := D.invL *ᵥ (y₀ - D.mean)
  let uw := D.invL *ᵥ w
  ⟨∑ k : Fin n, (D.diagD k)⁻¹ * (uw k) ^ 2,
   ∑ k : Fin n, (D.diagD k)⁻¹ * (uw k) * (u₀ k),
   ∑ k : Fin n, (D.diagD k)⁻¹ * (u₀ k) ^ 2⟩

def rareQuadProfile (R : RareRadiativeDataset) (y₀ w : ℚ) : RatQuadProfile :=
  let v := R.expSigma ^ 2 + R.smTheorySigma ^ 2
  ⟨w ^ 2 / v, w * (y₀ - R.expMean) / v, (y₀ - R.expMean) ^ 2 / v⟩

theorem covQuadProfile_evalR_eq {n : ℕ} (D : RatCovDataset n) (y₀ w : Fin n → ℚ) (θ : ℝ) :
    D.toCovMeasurement.chi2Cov (fun i => (y₀ i : ℝ) + θ * (w i : ℝ)) =
      (covQuadProfile D y₀ w).evalR θ := by
  let u₀ : Fin n → ℚ := D.invL *ᵥ (y₀ - D.mean)
  let uw : Fin n → ℚ := D.invL *ᵥ w
  have hwhiten : ∀ k : Fin n,
      (D.toCovMeasurement.whiten (fun i => (y₀ i : ℝ) + θ * (w i : ℝ)) k) ^ 2 =
        ((D.diagD k)⁻¹ : ℝ) * ((u₀ k : ℝ) + θ * (uw k : ℝ)) ^ 2 := by
    intro k
    have hmul :
        (D.invL.map (Rat.cast : ℚ → ℝ) *ᵥ
            ((fun i => (y₀ i : ℝ) + θ * (w i : ℝ)) - fun i => (D.mean i : ℝ))) k =
          (u₀ k : ℝ) + θ * (uw k : ℝ) := by
      simp only [u₀, uw, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply]
      push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hw :
        D.toCovMeasurement.whiten (fun i => (y₀ i : ℝ) + θ * (w i : ℝ)) k =
          (Real.sqrt (D.diagD k : ℝ))⁻¹ * ((u₀ k : ℝ) + θ * (uw k : ℝ)) := by
      change (D.whitenMatrix *ᵥ ((fun i => (y₀ i : ℝ) + θ * (w i : ℝ)) -
        fun i => (D.mean i : ℝ))) k = _
      unfold RatCovDataset.whitenMatrix
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hmul]
    rw [hw, mul_pow, inv_pow, Real.sq_sqrt (by exact_mod_cast (D.diagD_pos k).le)]
  unfold CovMeasurement.chi2Cov covQuadProfile RatQuadProfile.evalR
  simp_rw [hwhiten]; push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem rareQuadProfile_evalR_eq (R : RareRadiativeDataset) (y₀ w : ℚ) (θ : ℝ) :
    rareChi2Real R ((y₀ : ℝ) + θ * (w : ℝ)) = (rareQuadProfile R y₀ w).evalR θ := by
  have hv : (R.expSigma : ℝ) ^ 2 + (R.smTheorySigma : ℝ) ^ 2 ≠ 0 := by
    have h1 : (0 : ℝ) < R.expSigma := by exact_mod_cast R.expSigma_pos
    have h2 : (0 : ℝ) < R.smTheorySigma := by exact_mod_cast R.smTheorySigma_pos
    positivity
  unfold rareChi2Real rareQuadProfile RatQuadProfile.evalR; push_cast; field_simp [hv]; ring

def obs9QuadProfile (w : Fin 9 → ℚ) : RatQuadProfile :=
  ((covQuadProfile lhcRun2HiggsCouplingCov ![1, 1, 1, 1, 1] ![w 0, w 1, w 2, w 3, w 4]).add
    (rareQuadProfile pdg2024WMass pdg2024WMass.smTheoryMean (w 5))).add
    (((rareQuadProfile hflavRareFlavor2024.bsToMuMu hflavRareFlavor2024.bsToMuMu.smTheoryMean
        (w 6)).add
      (rareQuadProfile hflavRareFlavor2024.bToXsGamma hflavRareFlavor2024.bToXsGamma.smTheoryMean
        (w 7))).add
      (rareQuadProfile hflavRareFlavor2024.deltaMBs hflavRareFlavor2024.deltaMBs.smTheoryMean
        (w 8)))

def zPoleQuadProfile (w : Fin 5 → ℚ) : RatQuadProfile :=
  covQuadProfile lepSldEWPrecision2006 smZPoleBaselineQ w

theorem obs9QuadProfile_evalR_eq (w : Fin 9 → ℚ) (θ : ℝ) :
    jointObs9Chi2Real (smObs9Baseline + θ • (fun i => (w i : ℝ))) =
      (obs9QuadProfile w).evalR θ := by
  unfold jointObs9Chi2Real obs9QuadProfile; simp only [RatQuadProfile.add_evalR]
  have hH :
      ![(smObs9Baseline + θ • fun i => (w i : ℝ)) 0, (smObs9Baseline + θ • fun i => (w i : ℝ)) 1,
        (smObs9Baseline + θ • fun i => (w i : ℝ)) 2, (smObs9Baseline + θ • fun i => (w i : ℝ)) 3,
        (smObs9Baseline + θ • fun i => (w i : ℝ)) 4] =
      fun i : Fin 5 => ((![1, 1, 1, 1, 1] : Fin 5 → ℚ) i : ℝ) +
        θ * ((![w 0, w 1, w 2, w 3, w 4] : Fin 5 → ℚ) i : ℝ) := by
    funext i; fin_cases i <;> simp [smObs9Baseline, smObs9BaselineQ]
  rw [hH, covQuadProfile_evalR_eq]
  have h5 : (smObs9Baseline + θ • fun i => (w i : ℝ)) 5 =
      (pdg2024WMass.smTheoryMean : ℝ) + θ * (w 5 : ℝ) := by simp [smObs9Baseline, smObs9BaselineQ]
  have h6 : (smObs9Baseline + θ • fun i => (w i : ℝ)) 6 =
      (hflavRareFlavor2024.bsToMuMu.smTheoryMean : ℝ) + θ * (w 6 : ℝ) := by
    simp [smObs9Baseline, smObs9BaselineQ]
  have h7 : (smObs9Baseline + θ • fun i => (w i : ℝ)) 7 =
      (hflavRareFlavor2024.bToXsGamma.smTheoryMean : ℝ) + θ * (w 7 : ℝ) := by
    simp [smObs9Baseline, smObs9BaselineQ]
  have h8 : (smObs9Baseline + θ • fun i => (w i : ℝ)) 8 =
      (hflavRareFlavor2024.deltaMBs.smTheoryMean : ℝ) + θ * (w 8 : ℝ) := by
    simp [smObs9Baseline, smObs9BaselineQ]
  rw [h5, h6, h7, h8, rareQuadProfile_evalR_eq, rareQuadProfile_evalR_eq,
    rareQuadProfile_evalR_eq, rareQuadProfile_evalR_eq]; ring

theorem zPoleQuadProfile_evalR_eq (w : Fin 5 → ℚ) (θ : ℝ) :
    zPoleDiagChi2Real (smZPoleBaseline + θ • (fun i => (w i : ℝ))) =
      (zPoleQuadProfile w).evalR θ := by
  unfold zPoleDiagChi2Real zPoleQuadProfile
  have hvec : smZPoleBaseline + θ • (fun i => (w i : ℝ)) =
      fun i => (smZPoleBaselineQ i : ℝ) + θ * (w i : ℝ) := by funext i; simp [smZPoleBaseline]
  rw [hvec, covQuadProfile_evalR_eq]

def obs9RayQ (w : Fin 9 → ℚ) (θ : ℚ) : Fin 9 → ℚ := smObs9BaselineQ + θ • w
def zPoleRayQ (w : Fin 5 → ℚ) (θ : ℚ) : Fin 5 → ℚ := smZPoleBaselineQ + θ • w

theorem obs9RayQ_jointChi2_eq (w : Fin 9 → ℚ) (θ : ℚ) (e : HEPDataSMEFTEntry)
    (hpred : e.obs9Pred = obs9RayQ w θ) : jointObs9Chi2 e = (obs9QuadProfile w).evalQ θ := by
  apply Rat.cast_injective (α := ℝ)
  rw [jointObs9Chi2_cast_eq_real, RatQuadProfile.evalQ_cast, ← obs9QuadProfile_evalR_eq]
  congr 1; funext i; rw [hpred]; simp [obs9RayQ, smObs9Baseline]

theorem zPoleRayQ_chi2_eq (w : Fin 5 → ℚ) (θ : ℚ) (e : HEPDataSMEFTEntry)
    (hpred : e.zPolePred = zPoleRayQ w θ) : zPoleDiagChi2 e = (zPoleQuadProfile w).evalQ θ := by
  apply Rat.cast_injective (α := ℝ)
  rw [zPoleDiagChi2_cast_eq_real, RatQuadProfile.evalQ_cast, ← zPoleQuadProfile_evalR_eq]
  congr 1; funext i; rw [hpred]; simp [zPoleRayQ, smZPoleBaseline]

theorem obs9QuadProfile_c_eq_sm (w : Fin 9 → ℚ) :
    (obs9QuadProfile w).c = jointObs9Chi2 smEntry := by
  have h := obs9RayQ_jointChi2_eq w 0 smEntry (by simp [obs9RayQ, smEntry])
  simpa [RatQuadProfile.evalQ] using h.symm

theorem zPoleQuadProfile_c_eq_sm (w : Fin 5 → ℚ) :
    (zPoleQuadProfile w).c = zPoleDiagChi2 smEntry := by
  have h := zPoleRayQ_chi2_eq w 0 smEntry (by simp [zPoleRayQ, smEntry])
  simpa [RatQuadProfile.evalQ] using h.symm

/-! ## 3. Exact Affine UV Directions & Exact Forward-Map Factorizations -/

def singletObs9DirQ : Fin 9 → ℚ :=
  ![-smeftVevSqQ, -smeftVevSqQ, -smeftVevSqQ, -smeftVevSqQ, -smeftVevSqQ, 0, 0, 0, 0]
def tripletObs9DirQ : Fin 9 → ℚ :=
  ![2 * smeftVevSqQ, (3 / 2) * smeftVevSqQ, 2 * smeftVevSqQ, 0, 2 * smeftVevSqQ,
    (pdg2024WMass.smTheoryMean / 2) * smeftMWSchemeFactorQ * smeftVevSqQ, 0, 0, 0]
def tripletZPoleDirQ : Fin 5 → ℚ := ewZPoleObs5MatrixQ *ᵥ ![-2, 1 / 2, 0, 0, 0, 0, 0, 0]
def zPrimeObs9DirQ : Fin 9 → ℚ :=
  ![0, -(1 / 8) * smeftVevSqQ, 0, -(1 / 2) * smeftVevSqQ, 0,
    (pdg2024WMass.smTheoryMean / 8) * smeftMWSchemeFactorQ * smeftVevSqQ, 0, 0, 0]
def zPrimeZPoleDirQ : Fin 5 → ℚ :=
  ewZPoleObs5MatrixQ *ᵥ ![-(1 / 2), -(1 / 8), 1 / 4, 1 / 2, -(1 / 12), -(1 / 3), 1 / 6, -(1 / 8)]
def leptoquarkS3Obs9DirQ : Fin 9 → ℚ :=
  ![0, 0, 0, 0, 0, 0, -smeftBsMuMuFactorQ * smeftVevSqQ * hflavRareFlavor2024.bsToMuMu.smTheoryMean,
    0, 0]
noncomputable def tripletToEW8 (lam : ℝ) (x : Fin 2 → ℝ) : Fin 8 → ℝ :=
  let c := matchTriplet lam x; ![c 4, c 3, 0, 0, 0, 0, 0, 0]

def singletObs9Profile : RatQuadProfile := obs9QuadProfile singletObs9DirQ
def tripletObs9Profile : RatQuadProfile := obs9QuadProfile tripletObs9DirQ
def tripletZPoleProfile : RatQuadProfile := zPoleQuadProfile tripletZPoleDirQ
def zPrimeObs9Profile : RatQuadProfile := obs9QuadProfile zPrimeObs9DirQ
def zPrimeZPoleProfile : RatQuadProfile := zPoleQuadProfile zPrimeZPoleDirQ
def leptoquarkS3Obs9Profile : RatQuadProfile := obs9QuadProfile leptoquarkS3Obs9DirQ

theorem singlet_obs9_chi2_eq_profile (kS lamS mS : ℝ) :
    jointObs9Chi2Real (bosonicObs9Map (matchSingletMin ![kS, mS])) =
      singletObs9Profile.evalR (kS ^ 2 / mS ^ 4) ∧
    jointObs9Chi2Real (bosonicObs9Map (matchSinglet ![kS, lamS, mS])) =
      singletObs9Profile.evalR (kS ^ 2 / mS ^ 4) := by
  have h1 : bosonicObs9Map (matchSingletMin ![kS, mS]) =
      smObs9Baseline + (kS ^ 2 / mS ^ 4) • (fun i => (singletObs9DirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchSingletMin,
        matchSinglet, singletObs9DirQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring)
  have h2 : bosonicObs9Map (matchSinglet ![kS, lamS, mS]) =
      smObs9Baseline + (kS ^ 2 / mS ^ 4) • (fun i => (singletObs9DirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchSinglet,
        singletObs9DirQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring)
  rw [h1, h2]; exact ⟨obs9QuadProfile_evalR_eq _ _, obs9QuadProfile_evalR_eq _ _⟩

theorem triplet_chi2_eq_profile (lam kXi mXi : ℝ) :
    jointObs9Chi2Real (bosonicObs9Map (matchTriplet lam ![kXi, mXi])) =
      tripletObs9Profile.evalR (kXi ^ 2 / mXi ^ 4) ∧
    zPoleDiagChi2Real (ewZPoleObs5Map (tripletToEW8 lam ![kXi, mXi])) =
      tripletZPoleProfile.evalR (kXi ^ 2 / mXi ^ 4) := by
  have h1 : bosonicObs9Map (matchTriplet lam ![kXi, mXi]) =
      smObs9Baseline + (kXi ^ 2 / mXi ^ 4) • (fun i => (tripletObs9DirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchTriplet,
        tripletObs9DirQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring)
  have h2 : ewZPoleObs5Map (tripletToEW8 lam ![kXi, mXi]) =
      smZPoleBaseline + (kXi ^ 2 / mXi ^ 4) • (fun i => (tripletZPoleDirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [ewZPoleObs5Map, ewZPoleObs5Matrix, tripletToEW8, matchTriplet, tripletZPoleDirQ,
        Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try ring)
  rw [h1, h2]; exact ⟨obs9QuadProfile_evalR_eq _ _, zPoleQuadProfile_evalR_eq _ _⟩

theorem zprime_chi2_eq_profile (gZ mZ : ℝ) :
    jointObs9Chi2Real (ewZPrimeObs9Map (matchZPrime ![gZ, mZ])) =
      zPrimeObs9Profile.evalR (gZ ^ 2 / mZ ^ 2) ∧
    zPoleDiagChi2Real (ewZPoleObs5Map (matchZPrime ![gZ, mZ])) =
      zPrimeZPoleProfile.evalR (gZ ^ 2 / mZ ^ 2) := by
  have h1 : ewZPrimeObs9Map (matchZPrime ![gZ, mZ]) =
      smObs9Baseline + (gZ ^ 2 / mZ ^ 2) • (fun i => (zPrimeObs9DirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [ewZPrimeObs9Map, ewZPrimeObs9Matrix, ewZPrimeObs9MatrixQ, matchZPrime,
        smY_H, smY_l, smY_e, smY_q, smY_u, smY_d, zPrimeObs9DirQ, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]; try ring)
  have h2 : ewZPoleObs5Map (matchZPrime ![gZ, mZ]) =
      smZPoleBaseline + (gZ ^ 2 / mZ ^ 2) • (fun i => (zPrimeZPoleDirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [ewZPoleObs5Map, ewZPoleObs5Matrix, matchZPrime, smY_H, smY_l, smY_e, smY_q,
        smY_u, smY_d, zPrimeZPoleDirQ, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try ring)
  rw [h1, h2]; exact ⟨obs9QuadProfile_evalR_eq _ _, zPoleQuadProfile_evalR_eq _ _⟩

theorem leptoquarkS3_chi2_eq_profile (yProd mS3 : ℝ) :
    jointObs9Chi2Real (leptoquarkObs9Map (matchLeptoquarkS3 ![yProd, mS3])) =
      leptoquarkS3Obs9Profile.evalR (yProd / mS3 ^ 2) := by
  have h1 : leptoquarkObs9Map (matchLeptoquarkS3 ![yProd, mS3]) =
      smObs9Baseline + (yProd / mS3 ^ 2) • (fun i => (leptoquarkS3Obs9DirQ i : ℝ)) := by
    funext i; fin_cases i <;>
      (simp [leptoquarkObs9Map, leptoquarkObs9Matrix, leptoquarkObs9MatrixQ,
        matchLeptoquarkS3, leptoquarkS3Obs9DirQ, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; try ring)
  rw [h1]; exact obs9QuadProfile_evalR_eq _ _

theorem zPoleRayQ_fixes_mZ (θ : ℚ) :
    zPoleRayQ tripletZPoleDirQ θ 0 = lepSldEWSMBenchmark2006 0 ∧
      zPoleRayQ zPrimeZPoleDirQ θ 0 = lepSldEWSMBenchmark2006 0 := by
  have hrow0 : ∀ v : Fin 8 → ℚ, (ewZPoleObs5MatrixQ *ᵥ v) 0 = 0 := fun v => by
    simp [ewZPoleObs5MatrixQ, Matrix.mulVec, dotProduct]
  constructor <;> simp [zPoleRayQ, tripletZPoleDirQ, zPrimeZPoleDirQ, smZPoleBaselineQ, hrow0]

theorem sm_obs9_chi2_tight :
    (4337 / 1000 : ℚ) < jointObs9Chi2 smEntry ∧ jointObs9Chi2 smEntry < 4338 / 1000 := by
  have hH : (15280 / 10000 : ℚ) < higgsChi2 smEntry ∧ higgsChi2 smEntry < 15281 / 10000 := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred smEntry smObs9BaselineQ
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num
  have hW : (12327 / 10000 : ℚ) < wMassChi2 smEntry ∧ wMassChi2 smEntry < 12328 / 10000 := by
    unfold wMassChi2 smEntry smObs9BaselineQ pdg2024WMass RareRadiativeDataset.chi2WithTheory
    simp; norm_num
  have hF : (15769 / 10000 : ℚ) < rareFlavorChi2 smEntry ∧ rareFlavorChi2 smEntry < 15770 / 10000 := by
    unfold rareFlavorChi2 smEntry smObs9BaselineQ hflavRareFlavor2024
      RareFlavorBundle.totalChi2WithTheory pdg2024BsToMuMu hflav2024BToXsGamma pdg2024DeltaMBs
      RareRadiativeDataset.chi2WithTheory
    simp; norm_num
  unfold jointObs9Chi2; exact ⟨by linarith, by linarith⟩

theorem sm_zpole_chi2_tight :
    (3835 / 1000 : ℚ) < zPoleDiagChi2 smEntry ∧ zPoleDiagChi2 smEntry < 3836 / 1000 := by
  unfold zPoleDiagChi2 smEntry smZPoleBaselineQ
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [lepSldEWPrecision2006, lepSldEWSMBenchmark2006, Matrix.mulVec, dotProduct,
    Fin.sum_univ_five]; norm_num

end EverythingIsALie.Occam
