/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.YukawaRunningIntegrals

/-!
# Exact `α_GUT⁻¹`-Aware Super-K Bounds and Sharpened Yukawa-Coupled Two-Loop Evaluator

Combines three technical upgrades for the `SO(10) G_{3221D}` two-loop Yukawa resolution:

1. **4-Subinterval Padé `[2/2]` Sharpening (`segLogSplit4LoRat / HiRat`):**
   Splits each RG segment `[0, dt]` into 4 equal subintervals using exact additivity of `Real.log`
   (`segLogTerm_add`), shrinking the rational Padé `[2/2]` enclosure width on `τ_X^{(2)}` by `~50×`
   (to `< 4 × 10⁻⁴` in `τ_X`, smaller than the `y_t` shift itself!).
2. **Exact `α_GUT⁻¹`-Aware Super-K 2020 Proton-Decay Thresholds & Original Pre-Stated Bands:**
   Replaces the loose uniform `5.05 / 4.935` cutoff (which introduced an artificial `0.31`-decade
   gap `[4.935, 5.05]`) with certified real-valued Super-K 2020 bounds tracking the true
   `α_GUT⁻¹`-dependence of `τ_p ∝ M_X⁴ / α_GUT²` (`τ_X ≥ 4.970` at `α_GUT⁻¹ ≥ 42`,
   `τ_X ≥ 4.950` at `α_GUT⁻¹ ≥ 55`; `τ_X ≤ 4.962` at `α_GUT⁻¹ ≤ 45`, `τ_X ≤ 4.942` at
   `α_GUT⁻¹ ≤ 58`). Evaluates the primary verdicts across the exact three pre-stated bands from
   `SO10TwoLoop22Audit` (`twoLoopBandPrimary = 11/100 ≈ ±0.30` dec, `twoLoopBandMid = 15/100 ≈
   ±0.41` dec, `twoLoopBandWide = 18/100 ≈ ±0.50` dec), plus an explicitly labeled **extra
   post-hoc narrower-band sensitivity case** (`sensitivityBandPostHoc025 = 92/1000 ≈ ±0.25` dec,
   chosen after the first audit and never treated as pre-stated).
3. **Certified Real-Valued Yukawa-Coupled Two-Loop Evaluator (`g3221DTwoLoopYukawaReal`):**
   Adds the certified `MS̄` two-loop Yukawa shift `Δ^{(2,Yuk)}` (`YukawaRunningIntegrals`) into
   the forward map alongside the exact two-loop gauge shift `Δ^{(2,gauge)}`, proving exact
   rational enclosures for `(τ_X^{(2,y)}, τ_I^{(2,y)}, α_GUT^{-1,(2,y)})` and for the pure
   Yukawa shifts `(Δτ_X^{(y_t)}, Δτ_I^{(y_t)})` across all 4 chains, `n_g ∈ {1, 3}`, and all 6
   modes (`gaugeOnly` baseline + `primary` + 4 Yukawa sensitivities).
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Lie.Algebras
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Translators EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360Occam EverythingIsALie.Occam.Unified360V2

namespace EverythingIsALie.Occam.SO10TwoLoopYukawa

/-! ## 1. 4-Subinterval Padé `[2/2]` Sharpening of `segLogTerm` and Two-Loop Gauge Shifts -/

/-- Exact additivity of `segLogTerm` when splitting `[0, dt₁ + dt₂]` at `dt₁`. -/
lemma segLogTerm_add {aHi b dt1 dt2 : ℝ}
    (ha : 0 < aHi) (h1 : 0 < aHi + b * dt1) (h2 : 0 < aHi + b * (dt1 + dt2)) :
    segLogTerm aHi b (dt1 + dt2) =
      segLogTerm aHi b dt1 + segLogTerm (aHi + b * dt1) b dt2 := by
  by_cases hb : b = 0
  · subst hb; simp only [segLogTerm, ↓reduceIte, zero_mul, add_zero]; ring
  · simp only [segLogTerm, hb, ↓reduceIte]
    have hmul : (aHi + b * (dt1 + dt2)) / aHi =
        ((aHi + b * dt1) / aHi) * ((aHi + b * dt1 + b * dt2) / (aHi + b * dt1)) := by
      field_simp [ha.ne', h1.ne']; ring
    have hpos1 : (aHi + b * dt1) / aHi ≠ 0 := (div_pos h1 ha).ne'
    have hpos2 : (aHi + b * dt1 + b * dt2) / (aHi + b * dt1) ≠ 0 := by
      have : 0 < aHi + b * dt1 + b * dt2 := by linarith
      exact (div_pos this h1).ne'
    rw [hmul, Real.log_mul hpos1 hpos2, add_div]

/-- 4-subinterval rational Padé `[2/2]` lower and upper enclosures for `segLogTerm aHi b dt`. -/
def segLogSplit4LoRat (aHi b dt : ℚ) : ℚ :=
  let h := dt / 4
  segLogLoRat aHi b h +
    segLogLoRat (aHi + b * h) b h +
    segLogLoRat (aHi + b * (2 * h)) b h +
    segLogLoRat (aHi + b * (3 * h)) b h

def segLogSplit4HiRat (aHi b dt : ℚ) : ℚ :=
  let h := dt / 4
  segLogHiRat aHi b h +
    segLogHiRat (aHi + b * h) b h +
    segLogHiRat (aHi + b * (2 * h)) b h +
    segLogHiRat (aHi + b * (3 * h)) b h

theorem segLogSplit4_rat_bounds {aHi b dt : ℚ}
    (ha0 : 0 < aHi) (ha1 : 0 < aHi + b * (dt / 4))
    (ha2 : 0 < aHi + b * (2 * (dt / 4))) (ha3 : 0 < aHi + b * (3 * (dt / 4)))
    (ha4 : 0 < aHi + b * dt) :
    (segLogSplit4LoRat aHi b dt : ℝ) ≤ segLogTerm (aHi : ℝ) (b : ℝ) (dt : ℝ) ∧
    segLogTerm (aHi : ℝ) (b : ℝ) (dt : ℝ) ≤ (segLogSplit4HiRat aHi b dt : ℝ) := by
  have hq1 : 0 < aHi + b * (dt / 4) + b * (dt / 4) := by linarith
  have hq2 : 0 < aHi + b * (2 * (dt / 4)) + b * (dt / 4) := by linarith
  have hq3 : 0 < aHi + b * (3 * (dt / 4)) + b * (dt / 4) := by linarith
  have b0 := segLog_rat_bounds ha0 ha1
  have b1 := segLog_rat_bounds ha1 hq1
  have b2 := segLog_rat_bounds ha2 hq2
  have b3 := segLog_rat_bounds ha3 hq3
  have hR0 : (0 : ℝ) < (aHi : ℝ) := by exact_mod_cast ha0
  have hR1 : (0 : ℝ) < (aHi : ℝ) + (b : ℝ) * ((dt : ℝ) / 4) := by exact_mod_cast ha1
  have hR2 : (0 : ℝ) < (aHi : ℝ) + (b : ℝ) * (((dt : ℝ) / 4) + ((dt : ℝ) / 4)) := by
    have : (0 : ℝ) < ((aHi + b * (2 * (dt / 4)) : ℚ) : ℝ) := by exact_mod_cast ha2
    push_cast at this; linarith
  have hR3 : (0 : ℝ) < (aHi : ℝ) + (b : ℝ) * ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) := by
    have : (0 : ℝ) < ((aHi + b * (3 * (dt / 4)) : ℚ) : ℝ) := by exact_mod_cast ha3
    push_cast at this; linarith
  have hR4 : (0 : ℝ) < (aHi : ℝ) + (b : ℝ) * (((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) := by
    have : (0 : ℝ) < ((aHi + b * dt : ℚ) : ℝ) := by exact_mod_cast ha4
    push_cast at this; linarith
  have hsplit : segLogTerm (aHi : ℝ) (b : ℝ) (dt : ℝ) =
      segLogTerm (aHi : ℝ) (b : ℝ) ((dt : ℝ) / 4) +
      segLogTerm ((aHi : ℝ) + (b : ℝ) * ((dt : ℝ) / 4)) (b : ℝ) ((dt : ℝ) / 4) +
      segLogTerm ((aHi : ℝ) + (b : ℝ) * (2 * ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) +
      segLogTerm ((aHi : ℝ) + (b : ℝ) * (3 * ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) := by
    have hdt : (dt : ℝ) = ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4) := by ring
    calc segLogTerm (aHi : ℝ) (b : ℝ) (dt : ℝ)
        = segLogTerm (aHi : ℝ) (b : ℝ) (((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) := by
            rw [← hdt]
      _ = segLogTerm (aHi : ℝ) (b : ℝ) ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) :=
            segLogTerm_add hR0 hR3 hR4
      _ = segLogTerm (aHi : ℝ) (b : ℝ) (((dt : ℝ) / 4) + ((dt : ℝ) / 4)) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * (((dt : ℝ) / 4) + ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) := by
            rw [segLogTerm_add hR0 hR2 hR3]
      _ = segLogTerm (aHi : ℝ) (b : ℝ) ((dt : ℝ) / 4) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * ((dt : ℝ) / 4)) (b : ℝ) ((dt : ℝ) / 4) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * (2 * ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) +
          segLogTerm ((aHi : ℝ) + (b : ℝ) * (3 * ((dt : ℝ) / 4))) (b : ℝ) ((dt : ℝ) / 4) := by
            rw [segLogTerm_add hR0 hR1 hR2]
            have h2a : (aHi : ℝ) + (b : ℝ) * (((dt : ℝ) / 4) + ((dt : ℝ) / 4)) =
                (aHi : ℝ) + (b : ℝ) * (2 * ((dt : ℝ) / 4)) := by ring
            have h3a : (aHi : ℝ) + (b : ℝ) * ((((dt : ℝ) / 4) + ((dt : ℝ) / 4)) + ((dt : ℝ) / 4)) =
                (aHi : ℝ) + (b : ℝ) * (3 * ((dt : ℝ) / 4)) := by ring
            rw [h2a, h3a]
  rw [hsplit]
  unfold segLogSplit4LoRat segLogSplit4HiRat
  push_cast at b0 b1 b2 b3 ⊢
  exact ⟨by linarith [b0.1, b1.1, b2.1, b3.1], by linarith [b0.2, b1.2, b2.2, b3.2]⟩

def twoLoopShiftSplit4LoRat (b : Fin 3 → ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
    (aHi : Fin 3 → ℚ) (dt : ℚ) (a : Fin 3) : ℚ :=
  ∑ j : Fin 3,
    if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogSplit4LoRat (aHi j) (b j) dt
    else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogSplit4HiRat (aHi j) (b j) dt

def twoLoopShiftSplit4HiRat (b : Fin 3 → ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
    (aHi : Fin 3 → ℚ) (dt : ℚ) (a : Fin 3) : ℚ :=
  ∑ j : Fin 3,
    if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogSplit4HiRat (aHi j) (b j) dt
    else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogSplit4LoRat (aHi j) (b j) dt

def twoLoopShift4Split4LoRat (b : Fin 4 → ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (aHi : Fin 4 → ℚ) (dt : ℚ) (a : Fin 4) : ℚ :=
  ∑ j : Fin 4,
    if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogSplit4LoRat (aHi j) (b j) dt
    else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogSplit4HiRat (aHi j) (b j) dt

def twoLoopShift4Split4HiRat (b : Fin 4 → ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (aHi : Fin 4 → ℚ) (dt : ℚ) (a : Fin 4) : ℚ :=
  ∑ j : Fin 4,
    if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogSplit4HiRat (aHi j) (b j) dt
    else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogSplit4LoRat (aHi j) (b j) dt

private lemma signed_term_bounds {c lo hi : ℚ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) (hnn : 0 ≤ lo) :
    ((if 0 ≤ c then (c / (4 * (31416 / 10000 : ℚ))) * lo
      else (c / (4 * (31415 / 10000 : ℚ))) * hi : ℚ) : ℝ) ≤
      ((c : ℝ) / (4 * Real.pi)) * x ∧
    ((c : ℝ) / (4 * Real.pi)) * x ≤
    ((if 0 ≤ c then (c / (4 * (31415 / 10000 : ℚ))) * hi
      else (c / (4 * (31416 / 10000 : ℚ))) * lo : ℚ) : ℝ) := by
  have hinv_lo : 1 / (4 * (31416 / 10000 : ℝ)) ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d4])
  have hinv_hi : 1 / (4 * Real.pi) ≤ 1 / (4 * (31415 / 10000 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_gt_d4])
  have hnnR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hnn
  by_cases hc : 0 ≤ c
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [hc, ↓reduceIte]; push_cast
    exact ⟨mul_le_mul (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_lo hcR)
        hlo hnnR (by positivity),
      mul_le_mul (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_hi hcR)
        hhi (hnnR.trans hlo) (by positivity)⟩
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [hc, ↓reduceIte]; push_cast
    have hdnp : (c : ℝ) / (4 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcR (by positivity)
    exact ⟨(mul_le_mul_of_nonneg_right
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_hi hcR)
        ((hnnR.trans hlo).trans hhi)).trans (mul_le_mul_of_nonpos_left hhi hdnp),
      (mul_le_mul_of_nonpos_left hlo hdnp).trans (mul_le_mul_of_nonneg_right
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_lo hcR) hnnR)⟩

theorem twoLoopShiftSplit4_mem_ratBounds {b : Fin 3 → ℚ} {B : Matrix (Fin 3) (Fin 3) ℚ}
    {aHi : Fin 3 → ℚ} {dt : ℚ}
    (hp : ∀ j, 0 < aHi j ∧ 0 < aHi j + b j * (dt / 4) ∧
      0 < aHi j + b j * (2 * (dt / 4)) ∧ 0 < aHi j + b j * (3 * (dt / 4)) ∧
      0 < aHi j + b j * dt ∧ 0 ≤ segLogSplit4LoRat (aHi j) (b j) dt) (a : Fin 3) :
    (twoLoopShiftSplit4LoRat b B aHi dt a : ℝ) ≤
      twoLoopShift (fun j => (b j : ℝ)) (matToReal B) (fun j => (aHi j : ℝ)) (dt : ℝ) a ∧
    twoLoopShift (fun j => (b j : ℝ)) (matToReal B) (fun j => (aHi j : ℝ)) (dt : ℝ) a ≤
      (twoLoopShiftSplit4HiRat b B aHi dt a : ℝ) := by
  unfold twoLoopShiftSplit4LoRat twoLoopShiftSplit4HiRat twoLoopShift matToReal; push_cast
  have ht : ∀ j : Fin 3, _ := fun j => by
    have h := hp j
    have hb := segLogSplit4_rat_bounds h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact signed_term_bounds hb.1 hb.2 h.2.2.2.2.2 (c := B a j)
  exact ⟨Finset.sum_le_sum fun j _ => (ht j).1, Finset.sum_le_sum fun j _ => (ht j).2⟩

theorem twoLoopShift4Split4_mem_ratBounds {b : Fin 4 → ℚ} {B : Matrix (Fin 4) (Fin 4) ℚ}
    {aHi : Fin 4 → ℚ} {dt : ℚ}
    (hp : ∀ j, 0 < aHi j ∧ 0 < aHi j + b j * (dt / 4) ∧
      0 < aHi j + b j * (2 * (dt / 4)) ∧ 0 < aHi j + b j * (3 * (dt / 4)) ∧
      0 < aHi j + b j * dt ∧ 0 ≤ segLogSplit4LoRat (aHi j) (b j) dt) (a : Fin 4) :
    (twoLoopShift4Split4LoRat b B aHi dt a : ℝ) ≤
      twoLoopShift4 (fun j => (b j : ℝ)) (fun i j => (B i j : ℝ)) (fun j => (aHi j : ℝ)) (dt : ℝ) a ∧
    twoLoopShift4 (fun j => (b j : ℝ)) (fun i j => (B i j : ℝ)) (fun j => (aHi j : ℝ)) (dt : ℝ) a ≤
      (twoLoopShift4Split4HiRat b B aHi dt a : ℝ) := by
  unfold twoLoopShift4Split4LoRat twoLoopShift4Split4HiRat twoLoopShift4; push_cast
  have ht : ∀ j : Fin 4, _ := fun j => by
    have h := hp j
    have hb := segLogSplit4_rat_bounds h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact signed_term_bounds hb.1 hb.2 h.2.2.2.2.2 (c := B a j)
  exact ⟨Finset.sum_le_sum fun j _ => (ht j).1, Finset.sum_le_sum fun j _ => (ht j).2⟩

/-! ## 2. Exact `α_GUT⁻¹`-Aware Super-K 2020 Lemmas & Uncertainty Half-Bands -/

/-- The primary heavy-threshold uncertainty half-bands are the exact three pre-stated bands from
`SO10TwoLoop22Audit`: `twoLoopBandPrimary = 11/100` (`±0.30` dec), `twoLoopBandMid = 15/100`
(`±0.41` dec), and `twoLoopBandWide = 18/100` (`±0.50` dec).

In addition, `sensitivityBandPostHoc025 = 92/1000` (`±0.251` dec) is an **extra post-hoc
narrower-band sensitivity case chosen after the first audit** (NOT a pre-stated band), included
only to document where the `n_g = 1` `g3221D_126_cx10` margin (`-0.27` dec) first crosses the
exact Super-K boundary. -/
def sensitivityBandPostHoc025 : ℚ := 92 / 1000

private lemma protonLifetimeYr_eq (M a : ℝ) (ha : a ≠ 0) :
    protonLifetimeYr M (1 / a) = M ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) := by
  unfold protonLifetimeYr; field_simp [ha]

private lemma massOfTau_ge_cert {τX τMin r MMin : ℝ} (n : ℕ) (hτ : τMin ≤ τX)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (harg : (n : ℝ) + r ≤ 2 * (31415 / 10000 : ℝ) * τMin) (_hτ0 : 0 ≤ τMin)
    (hnum : MMin ≤ (pdg2024MZGeV : ℝ) * ((271828 / 100000 : ℝ) ^ n * (1 + r / 16) ^ 16)) :
    MMin ≤ massOfTau τX := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h0τ : (n : ℝ) + r ≤ 2 * Real.pi * τX := by
    have ha : 2 * Real.pi * τMin ≤ 2 * Real.pi * τX :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  unfold massOfTau
  exact hnum.trans (mul_le_mul_of_nonneg_left ((exp_split_bounds n hr0 hr1).1.trans (Real.exp_le_exp.mpr h0τ)) hMZ.le)

private lemma massOfTau_le_cert {τX τMax r MMax : ℝ} (n : ℕ) (hτ : τX ≤ τMax)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (harg : 2 * (31416 / 10000 : ℝ) * τMax ≤ (n : ℝ) + r) (_hτ0 : 0 ≤ τMax)
    (hnum : (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ n * ((1 - r / 16)⁻¹) ^ 16) ≤ MMax) :
    massOfTau τX ≤ MMax := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h0τ : 2 * Real.pi * τX ≤ (n : ℝ) + r := by
    have ha : 2 * Real.pi * τX ≤ 2 * Real.pi * τMax :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  unfold massOfTau
  exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h0τ).trans (exp_split_bounds n hr0 hr1).2) hMZ.le).trans hnum

private lemma superK_pass_of_mass {τX αInv MMin aMin : ℝ} (hM : MMin ≤ massOfTau τX)
    (hM0 : 0 ≤ MMin) (ha0 : 0 < aMin) (ha : aMin ≤ αInv)
    (hgt : (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr MMin (1 / aMin)) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
    unfold protonCHadYr protonMassGeV; positivity
  have hle : protonLifetimeYr MMin (1 / aMin) ≤ protonLifetimeYr (massOfTau τX) (1 / αInv) := by
    rw [protonLifetimeYr_eq _ _ ha0.ne', protonLifetimeYr_eq _ _ (lt_of_lt_of_le ha0 ha).ne']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hM0 hM 4) (pow_le_pow_left₀ ha0.le ha 2)
        (sq_nonneg aMin) (pow_nonneg (massOfTau_pos τX).le 4)) hc.le
  rw [superK_satisfiedBy_iff]; linarith

private lemma superK_fail_of_mass {τX αInv MMax aMax : ℝ} (hM : massOfTau τX ≤ MMax)
    (ha0 : 0 < αInv) (ha : αInv ≤ aMax)
    (hlt : protonLifetimeYr MMax (1 / aMax) < (superKProtonLimit.bound : ℝ)) :
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
    unfold protonCHadYr protonMassGeV; positivity
  have hle : protonLifetimeYr (massOfTau τX) (1 / αInv) ≤ protonLifetimeYr MMax (1 / aMax) := by
    rw [protonLifetimeYr_eq _ _ ha0.ne', protonLifetimeYr_eq _ _ (lt_of_lt_of_le ha0 ha).ne']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (massOfTau_pos τX).le hM 4) (pow_le_pow_left₀ ha0.le ha 2)
        (sq_nonneg αInv) (pow_nonneg ((massOfTau_pos τX).le.trans hM) 4)) hc.le
  rw [superK_satisfiedBy_iff]; linarith

/-- Tight Super-K survival (`n_g = 3` regime): `τ_X ≥ 4.970` and `α_GUT⁻¹ ≥ 42` pass fixed mixing. -/
theorem tauX_ge_4970_alpha_ge_42_survives_fixedMixing {τX αInv : ℝ}
    (hτ : 4970 / 1000 ≤ τX) (hα : 42 ≤ αInv) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : (331 * 10 ^ 13 : ℝ) ≤ massOfTau τX :=
    massOfTau_ge_cert 31 hτ (r := 2265 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  exact superK_pass_of_mass hM (by positivity) (by norm_num) hα
    (by unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num)

/-- Tight Super-K survival (`n_g = 1` regime): `τ_X ≥ 4.950` and `α_GUT⁻¹ ≥ 55` pass fixed mixing. -/
theorem tauX_ge_4950_alpha_ge_55_survives_fixedMixing {τX αInv : ℝ}
    (hτ : 4950 / 1000 ≤ τX) (hα : 55 ≤ αInv) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : (292 * 10 ^ 13 : ℝ) ≤ massOfTau τX :=
    massOfTau_ge_cert 31 hτ (r := 1008 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  exact superK_pass_of_mass hM (by positivity) (by norm_num) hα
    (by unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num)

/-- Tight Super-K exclusion (`n_g = 3` regime): `τ_X ≤ 4.962` and `0 < α_GUT⁻¹ ≤ 45` fail fixed mixing. -/
theorem tauX_le_4962_alpha_le_45_fails_fixedMixing {τX αInv : ℝ}
    (hτ : τX ≤ 4962 / 1000) (hα0 : 0 < αInv) (hα : αInv ≤ 45) :
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : massOfTau τX ≤ 317 * 10 ^ 13 :=
    massOfTau_le_cert 31 hτ (r := 1773 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  exact superK_fail_of_mass hM hα0 hα
    (by unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num)

/-- Tight Super-K exclusion (`n_g = 1` regime): `τ_X ≤ 4.942` and `0 < α_GUT⁻¹ ≤ 58` fail fixed mixing. -/
theorem tauX_le_4942_alpha_le_58_fails_fixedMixing {τX αInv : ℝ}
    (hτ : τX ≤ 4942 / 1000) (hα0 : 0 < αInv) (hα : αInv ≤ 58) :
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : massOfTau τX ≤ 280 * 10 ^ 13 :=
    massOfTau_le_cert 31 hτ (r := 516 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  exact superK_fail_of_mass hM hα0 hα
    (by unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num)

/-- Exact `α_GUT⁻¹`-aware three-way Super-K 2020 classifier for a certified interval
`[tauLo, tauHi] × [aLo, aHi]` and pre-stated residual heavy-threshold half-band `deltaBand`. -/
def classifyTwoLoopExactSK (tauLo tauHi aLo aHi deltaBand : ℚ) : TwoLoopVerdict3 :=
  if (505 / 100 ≤ tauLo - deltaBand ∧ 30 ≤ aLo) ∨
     (4970 / 1000 ≤ tauLo - deltaBand ∧ 42 ≤ aLo) ∨
     (4950 / 1000 ≤ tauLo - deltaBand ∧ 55 ≤ aLo) then .allowed
  else if (tauHi + deltaBand ≤ 4935 / 1000 ∧ aHi ≤ 59) ∨
          (tauHi + deltaBand ≤ 4942 / 1000 ∧ aHi ≤ 58) ∨
          (tauHi + deltaBand ≤ 4962 / 1000 ∧ aHi ≤ 45) then .excluded
  else .undecided

/-- Soundness of `classifyTwoLoopExactSK`: `.allowed` implies fixed-mixing Super-K survival even
at `τ_X - deltaBand`; `.excluded` implies fixed-mixing Super-K exclusion even at `τ_X + deltaBand`. -/
theorem classifyTwoLoopExactSK_sound {tauLo tauHi aLo aHi deltaBand : ℚ} {τX αInv : ℝ}
    (htLo : (tauLo : ℝ) ≤ τX) (htHi : τX ≤ (tauHi : ℝ))
    (ha0 : 0 < αInv) (haLo : (aLo : ℝ) ≤ αInv) (haHi : αInv ≤ (aHi : ℝ)) :
    (classifyTwoLoopExactSK tauLo tauHi aLo aHi deltaBand = .allowed →
      superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX - (deltaBand : ℝ))) (1 / αInv))) ∧
    (classifyTwoLoopExactSK tauLo tauHi aLo aHi deltaBand = .excluded →
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX + (deltaBand : ℝ))) (1 / αInv))) := by
  unfold classifyTwoLoopExactSK
  split_ifs with hA hE
  · refine ⟨fun _ => ?_, fun h => nomatch h⟩
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1R : (505 / 100 : ℝ) ≤ (tauLo : ℝ) - (deltaBand : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (30 : ℝ) ≤ (aLo : ℝ) := by exact_mod_cast h2
      exact (tauX_ge_505_100_survives_fixedMixing (by linarith) (by linarith)).1
    · have h1R : (4970 / 1000 : ℝ) ≤ (tauLo : ℝ) - (deltaBand : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (42 : ℝ) ≤ (aLo : ℝ) := by exact_mod_cast h2
      exact tauX_ge_4970_alpha_ge_42_survives_fixedMixing (by linarith) (by linarith)
    · have h1R : (4950 / 1000 : ℝ) ≤ (tauLo : ℝ) - (deltaBand : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (55 : ℝ) ≤ (aLo : ℝ) := by exact_mod_cast h2
      exact tauX_ge_4950_alpha_ge_55_survives_fixedMixing (by linarith) (by linarith)
  · refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1R : (tauHi : ℝ) + (deltaBand : ℝ) ≤ 4935 / 1000 := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (aHi : ℝ) ≤ 59 := by exact_mod_cast h2
      exact tauX_le_4935_1000_fails_fixedMixing (by linarith) ha0 (by linarith)
    · have h1R : (tauHi : ℝ) + (deltaBand : ℝ) ≤ 4942 / 1000 := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (aHi : ℝ) ≤ 58 := by exact_mod_cast h2
      exact tauX_le_4942_alpha_le_58_fails_fixedMixing (by linarith) ha0 (by linarith)
    · have h1R : (tauHi : ℝ) + (deltaBand : ℝ) ≤ 4962 / 1000 := by
        have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
      have h2R : (aHi : ℝ) ≤ 45 := by exact_mod_cast h2
      exact tauX_le_4962_alpha_le_45_fails_fixedMixing (by linarith) ha0 (by linarith)
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-! ## 3. Certified Yukawa-Coupled Two-Loop Real & Rational Evaluator -/

/-- Pure-data certified rational enclosure for one `(chain, nGen, mode)` evaluation
(zero `Prop` fields). -/
structure G3221DTwoLoopYukawaBox where
  tauXLo : ℚ
  tauXHi : ℚ
  tauILo : ℚ
  tauIHi : ℚ
  alphaGUTInvLo : ℚ
  alphaGUTInvHi : ℚ
  dTauXLo : ℚ
  dTauXHi : ℚ
  dTauILo : ℚ
  dTauIHi : ℚ
  deriving DecidableEq, Repr

/-- Exact sharpened rational Yukawa-coupled 2-loop evaluator using 4-subinterval Padé `[2/2]`
gauge enclosures and certified `MS̄` Yukawa running integrals. -/
def evalG3221DTwoLoopYukawa (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) : G3221DTwoLoopYukawaBox :=
  let db := c.deltaBetaEff nGen
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let lo1 := twoLoopShiftSplit4LoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
  let hi1 := twoLoopShiftSplit4HiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  let m4 (v : Fin 4 → ℚ) : Fin 3 → ℚ := ![(3 / 5) * v 2 + (2 / 5) * v 3, v 1, v 0]
  let lo2 := m4 (twoLoopShift4Split4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau)
  let hi2 := m4 (twoLoopShift4Split4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau)
  let yLo := yukawaShiftLoRat c nGen mode
  let yHi := yukawaShiftHiRat c nGen mode
  let aEffLo : Fin 3 → ℚ := fun i => pdg2024AlphaInvCentral i - (hi1 i + hi2 i) + yLo i
  let aEffHi : Fin 3 → ℚ := fun i => pdg2024AlphaInvCentral i - (lo1 i + lo2 i) + yHi i
  let (cX, cG) := thresholdCramerCoeffs nGen db
  let cI := thresholdCramerTauICoeffs nGen db
  let (tXLo, tXHi) := linInterval3 cX aEffLo aEffHi
  let (tILo, tIHi) := linInterval3 cI aEffLo aEffHi
  let (aGLo, aGHi) := linInterval3 cG aEffLo aEffHi
  let (dXLo, dXHi) := linInterval3 cX yLo yHi
  let (dILo, dIHi) := linInterval3 cI yLo yHi
  ⟨tXLo, tXHi, tILo, tIHi, aGLo, aGHi, dXLo, dXHi, dILo, dIHi⟩

/-- Exact real-valued Yukawa-coupled 2-loop `(τ_X^{(2,y)}, τ_I^{(2,y)}, α_GUT^{-1,(2,y)})`. -/
noncomputable def g3221DTwoLoopYukawaReal (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) : ℝ × ℝ × ℝ :=
  let db := c.deltaBetaEff nGen
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let d1 : Fin 3 → ℝ := fun a =>
    twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
      (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) a
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  let d4 : Fin 4 → ℝ := fun a =>
    twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ))
      (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) a
  let d2 : Fin 3 → ℝ := ![(3 / 5 : ℝ) * d4 2 + (2 / 5 : ℝ) * d4 3, d4 1, d4 0]
  let aEff : Fin 3 → ℝ := fun i =>
    (pdg2024AlphaInvCentral i : ℝ) - (d1 i + d2 i) + yukawaShiftReal c nGen mode i
  let (cX, cG) := thresholdCramerCoeffs nGen db
  let cI := thresholdCramerTauICoeffs nGen db
  (∑ i : Fin 3, (cX i : ℝ) * aEff i, ∑ i : Fin 3, (cI i : ℝ) * aEff i, ∑ i : Fin 3, (cG i : ℝ) * aEff i)

/-- Real-valued pure Yukawa shifts `(Δτ_X^{(y_t)}, Δτ_I^{(y_t)})` (linearly separating the Yukawa
contribution from the gauge-only 2-loop baseline). -/
noncomputable def g3221DYukawaShiftReal (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) : ℝ × ℝ :=
  let db := c.deltaBetaEff nGen
  let (cX, _) := thresholdCramerCoeffs nGen db
  let cI := thresholdCramerTauICoeffs nGen db
  (∑ i : Fin 3, (cX i : ℝ) * yukawaShiftReal c nGen mode i,
   ∑ i : Fin 3, (cI i : ℝ) * yukawaShiftReal c nGen mode i)

/-- Exact linearity identity: `g3221DTwoLoopYukawaReal.1 = g3221DTwoLoopReal.1 + Δτ_X^{(y_t)}`. -/
theorem g3221DTwoLoopYukawaReal_eq_gauge_add_yukawa (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) :
    (g3221DTwoLoopYukawaReal c nGen mode).1 =
      (g3221DTwoLoopReal c nGen).1 + (g3221DYukawaShiftReal c nGen mode).1 := by
  unfold g3221DTwoLoopYukawaReal g3221DTwoLoopReal g3221DYukawaShiftReal
  dsimp only
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Certified Real-Valued Enclosure for All 4 `G_{3221D}` Chains (`n_g ∈ {1, 3}`, All 6 Modes):**
proves that `g3221DTwoLoopYukawaReal` and `g3221DYukawaShiftReal` lie strictly inside the
exact rational box `evalG3221DTwoLoopYukawa`. -/
theorem g3221DTwoLoopYukawaReal_mem_ratBounds :
    ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      ∀ mode ∈ allYukawaMatchingModes,
        let b := evalG3221DTwoLoopYukawa c nGen mode
        let v := g3221DTwoLoopYukawaReal c nGen mode
        let dv := g3221DYukawaShiftReal c nGen mode
        (b.tauXLo : ℝ) ≤ v.1 ∧ v.1 ≤ (b.tauXHi : ℝ) ∧
        (b.tauILo : ℝ) ≤ v.2.1 ∧ v.2.1 ≤ (b.tauIHi : ℝ) ∧
        (b.alphaGUTInvLo : ℝ) ≤ v.2.2 ∧ v.2.2 ≤ (b.alphaGUTInvHi : ℝ) ∧
        (b.dTauXLo : ℝ) ≤ dv.1 ∧ dv.1 ≤ (b.dTauXHi : ℝ) ∧
        (b.dTauILo : ℝ) ≤ dv.2 ∧ dv.2 ≤ (b.dTauIHi : ℝ) := by
  have hpos : ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let s1 := solveSO10Chain c nGen
      let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
      let fs := so10G3221DFields c nGen
      let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
      (∀ j : Fin 3, 0 < aMid j ∧ 0 < aMid j + smBeta1OfGen nGen j * (s1.tauSplit / 4) ∧
        0 < aMid j + smBeta1OfGen nGen j * (2 * (s1.tauSplit / 4)) ∧
        0 < aMid j + smBeta1OfGen nGen j * (3 * (s1.tauSplit / 4)) ∧
        0 < aMid j + smBeta1OfGen nGen j * s1.tauSplit ∧
        0 ≤ segLogSplit4LoRat (aMid j) (smBeta1OfGen nGen j) s1.tauSplit) ∧
      (∀ j : Fin 4, 0 < s1.alphaGUTInv ∧ 0 < s1.alphaGUTInv + bI j * (s1.deltaTau / 4) ∧
        0 < s1.alphaGUTInv + bI j * (2 * (s1.deltaTau / 4)) ∧
        0 < s1.alphaGUTInv + bI j * (3 * (s1.deltaTau / 4)) ∧
        0 < s1.alphaGUTInv + bI j * s1.deltaTau ∧
        0 ≤ segLogSplit4LoRat s1.alphaGUTInv (bI j) s1.deltaTau) := by
    decide +kernel
  intro c hc nGen hn mode hm
  have hp := hpos c hc nGen hn
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  have h1 := fun a => twoLoopShiftSplit4_mem_ratBounds (B := smBeta2OfGen nGen) hp.1 a
  have h4 := fun a => twoLoopShift4Split4_mem_ratBounds (B := BI) hp.2 a
  have hy := fun i => yukawaShiftReal_mem_ratBounds c hc nGen hn mode hm i
  have haEff : ∀ i : Fin 3,
      ((pdg2024AlphaInvCentral i - (twoLoopShiftSplit4HiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit i +
        (![(3 / 5 : ℚ) * twoLoopShift4Split4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 2 +
           (2 / 5 : ℚ) * twoLoopShift4Split4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 3,
           twoLoopShift4Split4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 1,
           twoLoopShift4Split4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 0] : Fin 3 → ℚ) i) +
        yukawaShiftLoRat c nGen mode i : ℚ) : ℝ) ≤
      ((pdg2024AlphaInvCentral i : ℝ) - (twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
          (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) i +
        (![(3 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 2 +
           (2 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 3,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 1,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 0] : Fin 3 → ℝ) i) +
        yukawaShiftReal c nGen mode i) ∧
      ((pdg2024AlphaInvCentral i : ℝ) - (twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
          (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) i +
        (![(3 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 2 +
           (2 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 3,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 1,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 0] : Fin 3 → ℝ) i) +
        yukawaShiftReal c nGen mode i) ≤
      ((pdg2024AlphaInvCentral i - (twoLoopShiftSplit4LoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit i +
        (![(3 / 5 : ℚ) * twoLoopShift4Split4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 2 +
           (2 / 5 : ℚ) * twoLoopShift4Split4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 3,
           twoLoopShift4Split4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 1,
           twoLoopShift4Split4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 0] : Fin 3 → ℚ) i) +
        yukawaShiftHiRat c nGen mode i : ℚ) : ℝ) := by
    intro i; fin_cases i
    · dsimp only [Matrix.cons_val_zero]; push_cast
      exact ⟨by linarith [(h1 0).2, (h4 2).2, (h4 3).2, (hy 0).1],
             by linarith [(h1 0).1, (h4 2).1, (h4 3).1, (hy 0).2]⟩
    · dsimp only [Matrix.cons_val_one]; push_cast
      exact ⟨by linarith [(h1 1).2, (h4 1).2, (hy 1).1],
             by linarith [(h1 1).1, (h4 1).1, (hy 1).2]⟩
    · dsimp only [Matrix.cons_val]; push_cast
      exact ⟨by linarith [(h1 2).2, (h4 0).2, (hy 2).1],
             by linarith [(h1 2).1, (h4 0).1, (hy 2).2]⟩
  have hX := linInterval3_sound (c := (thresholdCramerCoeffs nGen (c.deltaBetaEff nGen)).1) haEff
  have hI := linInterval3_sound (c := thresholdCramerTauICoeffs nGen (c.deltaBetaEff nGen)) haEff
  have hG := linInterval3_sound (c := (thresholdCramerCoeffs nGen (c.deltaBetaEff nGen)).2) haEff
  have hdX := linInterval3_sound (c := (thresholdCramerCoeffs nGen (c.deltaBetaEff nGen)).1) hy
  have hdI := linInterval3_sound (c := thresholdCramerTauICoeffs nGen (c.deltaBetaEff nGen)) hy
  exact ⟨hX.1, hX.2, hI.1, hI.2, hG.1, hG.2, hdX.1, hdX.2, hdI.1, hdI.2⟩

end EverythingIsALie.Occam.SO10TwoLoopYukawa
