/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.TorusThooftConvergence

/-!
# Infinite-Volume Order/Disorder Phase Dichotomy & Exact Critical-Coupling Duality `β_c^V = dualBeta β_c^W`

Combines exact free-BC ↔ cold-`+1`-BC infinite-volume Wilson ↔ 't Hooft duality
(`ColdBoxThooftDuality.lean`), periodic 4-torus convergence of both untwisted and
`H²(T⁴; ℤ₂)`-twist-summed 't Hooft disorder loops (`TorusThooftConvergence.lean`), and the
4D `ℤ₂` confinement–deconfinement theorems (`Z2DeconfinementMaster.lean`) to establish:

1. **Infinite-Volume 't Hooft String Tension & Exact Critical-Coupling Duality:**
   Defines `thooftSquareLoopLogArea`, `thooftStringTensionLower4D`, `thooftStringTensionUpper4D`,
   and `thooftCriticalCoupling4D := sInf { β > 0 | thooftStringTensionUpper4D β > 0 }`, proving
   `thooftStringTensionLower4D β = stringTensionLower4D (dualBeta β)`,
   `thooftStringTensionUpper4D β = stringTensionUpper4D (dualBeta β)`,
   **`thooftCriticalCoupling4D = dualBeta criticalCoupling4D`**, enclosure
   `dualBeta 20 ≤ thooftCriticalCoupling4D ≤ dualBeta (1 / 2 ^ 48)`, and the sharp threshold
   characterization.
2. **Explicit Small-`β` and Large-`β` Order/Disorder Phase Dichotomy (Explicit BCs on Both Sides):**
   - **Small-`β` window (`0 < β`, `2^46 * tanh β < 1`, witness `β = 1 / 2^48`):**
     free-BC bulk Wilson loops obey an **area law** with strictly positive string tension, while
     cold-`+1`-BC bulk 't Hooft disorder loops (agreed upon by both untwisted and `H²`-twist-summed
     periodic `T⁴(L_k)` limits) obey a **perimeter law** with exact vanishing 't Hooft string tension.
   - **Large-`β` window (`2^46 * exp(-2β) < 1`, witness `β = 20`):**
     free-BC bulk Wilson loops (agreed upon by cold-`+1` and periodic `T⁴(L_k)` limits) obey a
     **perimeter law** with exact vanishing Wilson string tension, while cold-`+1`-BC bulk 't Hooft
     disorder loops (agreed upon by both untwisted and `H²`-twist-summed periodic `T⁴(L_k)` limits)
     obey an **area law** with strictly positive dual string tension `≥ thermoStringTension (dualBeta β) > 0`.

**Scope boundary:** Exact self-duality proves `β_c^V = dualBeta β_c^W`, NOT that
`β_c^W = betaCrit` (`(1 / 2) * log (1 + √2)`) or that there is a single transition. Unless both
thresholds coincide at `betaCrit`, there is an intermediate coupling range between `β_c^W` and
`β_c^V` where Wilson and 't Hooft loops could share the same scaling law; accordingly, no
all-`β` exclusivity between Wilson and 't Hooft area laws is claimed outside the proved small-`β`
and large-`β` windows, and neither uniqueness nor order of the transition is claimed.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open Filter
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

noncomputable section

/-! ### 1. Infinite-Volume 't Hooft String Tension & Exact Duality `β_c^V = dualBeta β_c^W` -/

/-- Normalized `-log ⟨V_{n+1, n+1}⟩_∞ / (n + 1)^2` sequence for the cold-`+1`-BC bulk 't Hooft
disorder loop at coupling `β > 0`. -/
def thooftSquareLoopLogArea (β : ℝ) (n : ℕ) : ℝ :=
  -Real.log (thooftRectBulkLimit β (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

/-- Lower infinite-volume 't Hooft string tension `liminf_{n → ∞} -log V_∞(n+1, n+1, β) / (n+1)^2`. -/
def thooftStringTensionLower4D (β : ℝ) : ℝ :=
  liminf (thooftSquareLoopLogArea β) atTop

/-- Upper infinite-volume 't Hooft string tension `limsup_{n → ∞} -log V_∞(n+1, n+1, β) / (n+1)^2`. -/
def thooftStringTensionUpper4D (β : ℝ) : ℝ :=
  limsup (thooftSquareLoopLogArea β) atTop

/-- Critical coupling `β_c^V = inf { β > 0 | thooftStringTensionUpper4D β > 0 }` for the
infinite-volume 't Hooft disorder-loop string tension. -/
def thooftCriticalCoupling4D : ℝ :=
  sInf { β : ℝ | 0 < β ∧ 0 < thooftStringTensionUpper4D β }

lemma thooftSquareLoopLogArea_eq_dual {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    thooftSquareLoopLogArea β n = squareLoopLogArea (dualBeta β) n := by
  unfold thooftSquareLoopLogArea squareLoopLogArea
  rw [thooftRectBulkLimit_eq_wilsonRectBulkLimit (n + 1) (n + 1) hβ]
  rfl

/-- Exact duality of infinite-volume lower and upper string tensions (`∀ β > 0`). -/
theorem thooftStringTension4D_eq_dual {β : ℝ} (hβ : 0 < β) :
    thooftStringTensionLower4D β = stringTensionLower4D (dualBeta β) ∧
    thooftStringTensionUpper4D β = stringTensionUpper4D (dualBeta β) := by
  have hFun : thooftSquareLoopLogArea β = squareLoopLogArea (dualBeta β) :=
    funext (thooftSquareLoopLogArea_eq_dual hβ)
  unfold thooftStringTensionLower4D thooftStringTensionUpper4D stringTensionLower4D stringTensionUpper4D
  rw [hFun]; exact ⟨rfl, rfl⟩

/-- Monotonicity of infinite-volume 't Hooft string tensions in `β > 0` (non-decreasing). -/
theorem thooftStringTension4D_mono {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    thooftStringTensionLower4D β₁ ≤ thooftStringTensionLower4D β₂ ∧
    thooftStringTensionUpper4D β₁ ≤ thooftStringTensionUpper4D β₂ := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  rw [(thooftStringTension4D_eq_dual hβ₁).1, (thooftStringTension4D_eq_dual hβ₂).1,
      (thooftStringTension4D_eq_dual hβ₁).2, (thooftStringTension4D_eq_dual hβ₂).2]
  exact ⟨stringTensionLower4D_antitone (dualBeta_pos hβ₂) (dualBeta_le_dualBeta hβ₁ hLe),
         stringTensionUpper4D_antitone (dualBeta_pos hβ₂) (dualBeta_le_dualBeta hβ₁ hLe)⟩

/-- **Exact Critical-Coupling Duality `β_c^V = dualBeta β_c^W`:**
the infinite-volume 't Hooft critical threshold equals the Kramers–Wannier / Wegner dual of the
infinite-volume Wilson critical threshold `criticalCoupling4D`. -/
theorem thooftCriticalCoupling4D_eq_dualBeta_criticalCoupling4D :
    thooftCriticalCoupling4D = dualBeta criticalCoupling4D := by
  have hCrit := criticalCoupling4D_sharp_threshold
  have hCritPos : 0 < criticalCoupling4D := lt_of_lt_of_le (by norm_num) hCrit.1
  set S_V : Set ℝ := { β : ℝ | 0 < β ∧ 0 < thooftStringTensionUpper4D β }
  have hSmallPos : (0 : ℝ) < 1 / 2 ^ 48 := bulk4D_window_inhabited.1
  have hSmallInW : 0 < stringTensionUpper4D ((1 : ℝ) / 2 ^ 48) := by
    have hPos := thermoStringTension_pos hSmallPos bulk4D_window_inhabited.2
    have hLow := confined_stringTensionLower4D_ge hSmallPos bulk4D_window_inhabited.2
    have hB := stringTension4D_bounds hSmallPos
    linarith
  have hNe : S_V.Nonempty := by
    refine ⟨dualBeta ((1 : ℝ) / 2 ^ 48), dualBeta_pos hSmallPos, ?_⟩
    rw [(thooftStringTension4D_eq_dual (dualBeta_pos hSmallPos)).2, dualBeta_involutive hSmallPos]
    exact hSmallInW
  have hBddBelow : BddBelow S_V := ⟨0, fun β hβ => hβ.1.le⟩
  have hLe : dualBeta criticalCoupling4D ≤ thooftCriticalCoupling4D := by
    refine le_csInf hNe fun β hβ => ?_
    have hDualPos : 0 < dualBeta β := dualBeta_pos hβ.1
    have hWPos : 0 < stringTensionUpper4D (dualBeta β) := by
      have h2 : 0 < thooftStringTensionUpper4D β := hβ.2
      rwa [(thooftStringTension4D_eq_dual hβ.1).2] at h2
    have hDualLe : dualBeta β ≤ criticalCoupling4D := by
      by_contra hGt; push Not at hGt
      have h0 := (hCrit.2.2.2 (dualBeta β) hGt).2.1
      linarith
    have hAnti := dualBeta_le_dualBeta hDualPos hDualLe
    rwa [dualBeta_involutive hβ.1] at hAnti
  have hGe : thooftCriticalCoupling4D ≤ dualBeta criticalCoupling4D := by
    by_contra hLt; push Not at hLt
    set β₀ : ℝ := (dualBeta criticalCoupling4D + thooftCriticalCoupling4D) / 2
    have hDualCritPos : 0 < dualBeta criticalCoupling4D := dualBeta_pos hCritPos
    have hβ₀Gt : dualBeta criticalCoupling4D < β₀ := by dsimp only [β₀]; linarith
    have hβ₀Lt : β₀ < thooftCriticalCoupling4D := by dsimp only [β₀]; linarith
    have hβ₀Pos : 0 < β₀ := lt_trans hDualCritPos hβ₀Gt
    have hDualβ₀Lt : dualBeta β₀ < criticalCoupling4D := by
      have h := dualBeta_lt_dualBeta hDualCritPos hβ₀Gt
      rwa [dualBeta_involutive hCritPos] at h
    have hβ₀In : β₀ ∈ S_V := by
      refine ⟨hβ₀Pos, ?_⟩
      rw [(thooftStringTension4D_eq_dual hβ₀Pos).2]
      exact hCrit.2.2.1 (dualBeta β₀) (dualBeta_pos hβ₀Pos) hDualβ₀Lt
    have hInfLe : thooftCriticalCoupling4D ≤ β₀ := csInf_le hBddBelow hβ₀In
    linarith
  exact le_antisymm hGe hLe

/-- **Sharp Critical Threshold Characterization for `β_c^V = thooftCriticalCoupling4D`:**
`dualBeta 20 ≤ β_c^V ≤ dualBeta (1 / 2 ^ 48)`, separating vanishing 't Hooft string tension
(`0 < β < β_c^V`) from strictly positive upper 't Hooft string tension (`β > β_c^V`).
Note: this does NOT fix `β_c^W = β_c^V = betaCrit` or claim exclusivity between `β_c^W` and `β_c^V`. -/
theorem thooftCriticalCoupling4D_sharp_threshold :
    dualBeta 20 ≤ thooftCriticalCoupling4D ∧
    thooftCriticalCoupling4D ≤ dualBeta ((1 : ℝ) / 2 ^ 48) ∧
    (∀ β : ℝ, 0 < β → β < thooftCriticalCoupling4D →
      thooftStringTensionLower4D β = 0 ∧ thooftStringTensionUpper4D β = 0 ∧
      Tendsto (thooftSquareLoopLogArea β) atTop (nhds 0)) ∧
    (∀ β : ℝ, thooftCriticalCoupling4D < β → 0 < thooftStringTensionUpper4D β) := by
  have hCrit := criticalCoupling4D_sharp_threshold
  have hCritPos : 0 < criticalCoupling4D := lt_of_lt_of_le (by norm_num) hCrit.1
  rw [thooftCriticalCoupling4D_eq_dualBeta_criticalCoupling4D]
  refine ⟨dualBeta_le_dualBeta hCritPos hCrit.2.1,
    dualBeta_le_dualBeta (by norm_num) hCrit.1, ?_, ?_⟩
  · intro β hβ hLt
    have hGt : criticalCoupling4D < dualBeta β := by
      have h := dualBeta_lt_dualBeta hβ hLt
      rwa [dualBeta_involutive hCritPos] at h
    have h0 := hCrit.2.2.2 (dualBeta β) hGt
    rw [(thooftStringTension4D_eq_dual hβ).1, (thooftStringTension4D_eq_dual hβ).2]
    refine ⟨h0.1, h0.2.1, ?_⟩
    have hFun : thooftSquareLoopLogArea β = squareLoopLogArea (dualBeta β) :=
      funext (thooftSquareLoopLogArea_eq_dual hβ)
    rw [hFun]; exact h0.2.2
  · intro β hGt
    have hβ : 0 < β := lt_trans (dualBeta_pos hCritPos) hGt
    have hLt : dualBeta β < criticalCoupling4D := by
      have h := dualBeta_lt_dualBeta (dualBeta_pos hCritPos) hGt
      rwa [dualBeta_involutive hCritPos] at h
    rw [(thooftStringTension4D_eq_dual hβ).2]
    exact hCrit.2.2.1 (dualBeta β) (dualBeta_pos hβ) hLt

/-! ### 2. Explicit Small-`β` and Large-`β` Order/Disorder Phase Dichotomy (Explicit BCs) -/

/-- **Small-`β` Order/Disorder Phase Dichotomy (`0 < β`, `2^46 * tanh β < 1`):**
Inside the explicit small-`β` window:
- **Free-BC bulk Wilson loops (`wilsonRectBulkLimit 0 R T β`)** obey an **area law** with strictly
  positive string tension `≥ thermoStringTension β > 0`.
- **Cold-`+1`-BC bulk 't Hooft disorder loops (`thooftRectBulkLimit β R T`)** — which equal
  `wilsonRectBulkLimit 0 R T (dualBeta β)` and are agreed upon by BOTH untwisted and
  `H²(T⁴; ℤ₂)`-twist-summed periodic `T⁴(L_k)` limits as `L_k → ∞` — obey a **perimeter law**
  with `deconfPerimCoeff (dualBeta β) > 0` and exact vanishing 't Hooft string tension. -/
theorem z2_4d_smallBeta_order_disorder_dichotomy {β : ℝ} (hβ : 0 < β)
    (hSmall : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    -- (a) Wilson loop (free BC bulk): area law & strictly positive string tension
    (0 < thermoStringTension β ∧ thermoStringTension β ≤ stringTensionLower4D β ∧
      ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        wilsonRectBulkLimit 0 R T β ≤
          thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ))) ∧
    -- (b) 't Hooft disorder loop (cold-+1 BC bulk & periodic T⁴(L) limits): perimeter law & vanishing tension
    (0 < deconfPerimCoeff (dualBeta β) ∧
      thooftStringTensionLower4D β = 0 ∧ thooftStringTensionUpper4D β = 0 ∧
      (∀ R T : ℕ,
        Real.exp (-deconfPerimCoeff (dualBeta β) * (2 * (R + T : ℝ))) ≤ thooftRectBulkLimit β R T ∧
        thooftRectBulkLimit β R T ≤ 1) ∧
      (∀ (R T : ℕ) (L : ℕ → ℕ) [∀ k, NeZero (L k)], Tendsto L atTop atTop →
        Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β
          (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
          atTop (nhds (thooftRectBulkLimit β R T)) ∧
        Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β
          (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
          atTop (nhds (thooftRectBulkLimit β R T)))) := by
  have hSmall34 : (2 : ℝ) ^ 34 * Real.tanh β < 1 := by
    have htPos : 0 < Real.tanh β := tanh_pos_of_pos hβ
    have h2 : (2 : ℝ) ^ 34 ≤ (2 : ℝ) ^ 46 := by norm_num
    nlinarith
  have hLargeDual : (2 : ℝ) ^ 34 * Real.exp (-2 * dualBeta β) < 1 := by
    rwa [exp_neg_two_mul_dualBeta hβ]
  refine ⟨⟨thermoStringTension_pos hβ hSmall, confined_stringTensionLower4D_ge hβ hSmall,
      fun R T hR hT => (tendsto_wilsonRectBulk_centeredBox 0 R T hR hT hβ hSmall).2.2.2⟩,
    ⟨(deconf_window_bounds hLargeDual).2.2.1,
      by rw [(thooftStringTension4D_eq_dual hβ).1]; exact (deconfined_stringTension4D_eq_zero hLargeDual).1,
      by rw [(thooftStringTension4D_eq_dual hβ).2]; exact (deconfined_stringTension4D_eq_zero hLargeDual).2.1,
      fun R T => by
        rw [thooftRectBulkLimit_eq_wilsonRectBulkLimit R T hβ]
        exact wilsonRectBulkLimit_perimeter_law 0 R T hLargeDual,
      fun R T L _ hL => tendsto_torus_thooft_smallBeta hβ hSmall34 hL (rectPlaqAtZ4 0 R T)⟩⟩

/-- **Large-`β` Order/Disorder Phase Dichotomy (`2^46 * exp(-2β) < 1`):**
Inside the explicit large-`β` window:
- **Free-BC bulk Wilson loops (`wilsonRectBulkLimit 0 R T β`)** obey a **perimeter law** with
  `deconfPerimCoeff β > 0` and exact vanishing Wilson string tension.
- **Cold-`+1`-BC bulk 't Hooft disorder loops (`thooftRectBulkLimit β R T`)** — which equal
  `wilsonRectBulkLimit 0 R T (dualBeta β)` and are agreed upon by BOTH untwisted and
  `H²(T⁴; ℤ₂)`-twist-summed periodic `T⁴(L_k)` limits as `L_k → ∞` — obey an **area law** with
  strictly positive dual string tension `≥ thermoStringTension (dualBeta β) > 0`. -/
theorem z2_4d_largeBeta_order_disorder_dichotomy {β : ℝ}
    (hLarge46 : (2 : ℝ) ^ 46 * Real.exp (-2 * β) < 1) :
    -- (a) Wilson loop (free BC bulk): perimeter law & vanishing string tension
    (0 < β ∧ 0 < deconfPerimCoeff β ∧
      stringTensionLower4D β = 0 ∧ stringTensionUpper4D β = 0 ∧
      ∀ R T : ℕ,
        Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ))) ≤ wilsonRectBulkLimit 0 R T β ∧
        wilsonRectBulkLimit 0 R T β ≤ 1) ∧
    -- (b) 't Hooft disorder loop (cold-+1 BC bulk & periodic T⁴(L) limits): area law & strictly positive tension
    (0 < thermoStringTension (dualBeta β) ∧
      thermoStringTension (dualBeta β) ≤ thooftStringTensionLower4D β ∧
      (∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        thooftRectBulkLimit β R T ≤
          thermoAreaPrefactor (dualBeta β) * Real.exp (-thermoStringTension (dualBeta β) * (R * T : ℝ))) ∧
      (∀ (R T : ℕ) (L : ℕ → ℕ) [∀ k, NeZero (L k)], Tendsto L atTop atTop →
        Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β
          (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
          atTop (nhds (thooftRectBulkLimit β R T)) ∧
        Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β
          (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
          atTop (nhds (thooftRectBulkLimit β R T)))) := by
  have hLarge34 : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1 := by
    have hePos : 0 < Real.exp (-2 * β) := Real.exp_pos _
    have h2 : (2 : ℝ) ^ 34 ≤ (2 : ℝ) ^ 46 := by norm_num
    nlinarith
  have hβ : 0 < β := (z2GapWindow_dualBeta_of_largeBeta hLarge34).1
  have hβ' : 0 < dualBeta β := dualBeta_pos hβ
  have hSmallDual : (2 : ℝ) ^ 46 * Real.tanh (dualBeta β) < 1 := by
    rwa [tanh_dualBeta hβ]
  refine ⟨⟨hβ, (deconf_window_bounds hLarge34).2.2.1,
      (deconfined_stringTension4D_eq_zero hLarge34).1,
      (deconfined_stringTension4D_eq_zero hLarge34).2.1,
      fun R T => wilsonRectBulkLimit_perimeter_law 0 R T hLarge34⟩,
    ⟨thermoStringTension_pos hβ' hSmallDual,
      by rw [(thooftStringTension4D_eq_dual hβ).1]; exact confined_stringTensionLower4D_ge hβ' hSmallDual,
      fun R T hR hT => by
        rw [thooftRectBulkLimit_eq_wilsonRectBulkLimit R T hβ]
        exact (tendsto_wilsonRectBulk_centeredBox 0 R T hR hT hβ' hSmallDual).2.2.2,
      fun R T L _ hL => tendsto_torus_thooft_largeBeta hLarge34 hL (rectPlaqAtZ4 0 R T)⟩⟩

/-! ### 3. Concrete Non-Vacuous Witnesses (`β = 1 / 2^48` and `β = 20`) -/

/-- Explicit numerical verification that `β = 20` lies inside the strong large-`β` dichotomy
window `2^46 * exp(-2 * 20) < 1` (hence `dualBeta 20` lies inside the confined Wilson window). -/
lemma beta20_in_largeBeta46_window : (2 : ℝ) ^ 46 * Real.exp (-2 * (20 : ℝ)) < 1 := by
  have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hPow : (2 : ℝ) ^ 50 ≤ Real.exp 40 := by
    have h4 : (2 : ℝ) ^ 5 ≤ (5 / 2 : ℝ) ^ 4 := by norm_num
    calc (2 : ℝ) ^ 50 = ((2 : ℝ) ^ 5) ^ 10 := by norm_num
      _ ≤ ((5 / 2 : ℝ) ^ 4) ^ 10 := pow_le_pow_left₀ (by positivity) h4 10
      _ = (5 / 2 : ℝ) ^ 40 := by rw [← pow_mul]
      _ ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by positivity) h52 40
      _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
  have hExp : Real.exp (-2 * (20 : ℝ)) = (Real.exp 40)⁻¹ := by rw [← Real.exp_neg]; norm_num
  rw [hExp, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 40)]
  have hLt : (2 : ℝ) ^ 46 < (2 : ℝ) ^ 50 := by norm_num
  linarith

/-- **Concrete Non-Vacuous Small-`β` (`β = 1 / 2^48`) vs Large-`β` (`β = 20`) Order/Disorder
Witnesses:** verifies both rectangular `R × T` Wilson and 't Hooft scaling laws, exact
free-BC ↔ cold-`+1`-BC duality, and periodic `T⁴(L_k)` convergence at explicit couplings. -/
theorem sanity_small_and_large_beta_order_disorder_witnesses
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) :
    -- Witness 1: β = 1 / 2^48 (Wilson area law, 't Hooft perimeter law)
    (0 < stringTensionLower4D ((1 : ℝ) / 2 ^ 48) ∧
      thooftStringTensionUpper4D ((1 : ℝ) / 2 ^ 48) = 0 ∧
      wilsonRectBulkLimit 0 R T ((1 : ℝ) / 2 ^ 48) ≤
        thermoAreaPrefactor ((1 : ℝ) / 2 ^ 48) * Real.exp (-thermoStringTension ((1 : ℝ) / 2 ^ 48) * (R * T : ℝ)) ∧
      Real.exp (-deconfPerimCoeff (dualBeta ((1 : ℝ) / 2 ^ 48)) * (2 * (R + T : ℝ))) ≤
        thooftRectBulkLimit ((1 : ℝ) / 2 ^ 48) R T ∧
      Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) ((1 : ℝ) / 2 ^ 48)
        (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
        atTop (nhds (thooftRectBulkLimit ((1 : ℝ) / 2 ^ 48) R T))) ∧
    -- Witness 2: β = 20 (Wilson perimeter law, 't Hooft area law)
    (stringTensionUpper4D 20 = 0 ∧
      0 < thooftStringTensionLower4D 20 ∧
      Real.exp (-deconfPerimCoeff 20 * (2 * (R + T : ℝ))) ≤ wilsonRectBulkLimit 0 R T 20 ∧
      thooftRectBulkLimit 20 R T ≤
        thermoAreaPrefactor (dualBeta 20) * Real.exp (-thermoStringTension (dualBeta 20) * (R * T : ℝ)) ∧
      Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) 20
        (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
        atTop (nhds (thooftRectBulkLimit 20 R T))) := by
  have hS := z2_4d_smallBeta_order_disorder_dichotomy bulk4D_window_inhabited.1 bulk4D_window_inhabited.2
  have hL20 := z2_4d_largeBeta_order_disorder_dichotomy beta20_in_largeBeta46_window
  refine ⟨⟨lt_of_lt_of_le hS.1.1 hS.1.2.1, hS.2.2.2.1, hS.1.2.2 R T hR hT,
      (hS.2.2.2.2.1 R T).1, (hS.2.2.2.2.2 R T L hL).1⟩,
    ⟨hL20.1.2.2.2.1, lt_of_lt_of_le hL20.2.1 hL20.2.2.1, (hL20.1.2.2.2.2 R T).1,
      hL20.2.2.2.1 R T hR hT, (hL20.2.2.2.2 R T L hL).1⟩⟩

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
