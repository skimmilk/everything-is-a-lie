/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4PerimeterLaw

/-!
# 4D Pure `ℤ₂` Lattice Gauge Theory: Confinement–Deconfinement Phase Transition Master Theorem

Unifies our small-`β` confinement area law (`Z2D4BulkLimit.lean`), unconditional Griffiths
monotonicity (`Z2D4GKSMonotonicity.lean`), and large-`β` deconfined perimeter law
(`Z2D4PerimeterLaw.lean`) on the **exact same** 4D Euclidean pure `ℤ₂` Wilson lattice gauge
theory (`wilsonRectBulkExpect` and `wilsonRectBulkLimit`):

1. **Unconditional `ℤ⁴` Bulk Limit (`∀ β ≥ 0`):** Convergence along centered cubes `[-n, n]⁴`
   and arbitrary exhaustions `IsExhaustionZ4`, full `ℤ⁴` translation invariance, and coupling
   monotonicity in `β ≥ 0` via GKS-II.
2. **Confined Phase (`0 < β`, `2^46 * tanh β < 1`, witness `β = 1 / 2^48`):** Uniform finite-
   and infinite-volume exponential area law and strictly positive infinite-volume string tension
   `0 < thermoStringTension β ≤ stringTensionLower4D β ≤ stringTensionUpper4D β`.
3. **Deconfined Phase (`2^34 * exp(-2β) < 1`, witness `β = 20`):** Unconditional finite-volume
   lower bound, pure finite-volume perimeter law on all hypercubes and boxes with
   `R * T ≤ (L 2 + 1) * (L 3 + 1)`, pure infinite-volume perimeter law
   `exp (-deconfPerimCoeff β * 2(R + T)) ≤ wilsonRectBulkLimit v₀ R T β ≤ 1` with
   `deconfPerimCoeff β → 0` as `β → ∞`, and exact vanishing string tension
   `squareLoopLogArea β n → 0`.
4. **Single Sharp Critical Threshold `β_c ∈ [1 / 2^48, 20]`:** By GKS-II antitone monotonicity
   of the string tension in `β > 0`, `criticalCoupling4D` separates positive upper string
   tension (`∀ β ∈ (0, β_c)`) from exact vanishing string tension (`∀ β > β_c`).

**Scope boundary:** Neither the order of the transition (first-order vs continuous) nor the exact
numerical value of `β_c` (self-dual point `½ log(1 + √2)`) is claimed here.
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open Filter Topology
open scoped BigOperators

/-! ### 1. Infinite-Volume String Tension & GKS-II Monotonicity in `β > 0` -/

/-- Normalized `-log ⟨W_{n+1, n+1}⟩_∞ / (n + 1)^2` sequence at the origin `0 ∈ ℤ⁴`. -/
noncomputable def squareLoopLogArea (β : ℝ) (n : ℕ) : ℝ :=
  -Real.log (wilsonRectBulkLimit (fun _ => 0) (n + 1) (n + 1) β) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

/-- Lower infinite-volume string tension `liminf_{n → ∞} -log W_∞(n+1, n+1, β) / (n+1)^2`. -/
noncomputable def stringTensionLower4D (β : ℝ) : ℝ :=
  liminf (squareLoopLogArea β) atTop

/-- Upper infinite-volume string tension `limsup_{n → ∞} -log W_∞(n+1, n+1, β) / (n+1)^2`. -/
noncomputable def stringTensionUpper4D (β : ℝ) : ℝ :=
  limsup (squareLoopLogArea β) atTop

/-- Universal bounds `0 ≤ squareLoopLogArea β n ≤ -log(tanh β)` for all `β > 0`. -/
lemma squareLoopLogArea_bounds {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 ≤ squareLoopLogArea β n ∧ squareLoopLogArea β n ≤ -Real.log (Real.tanh β) := by
  have hB := wilsonRectBulkLimit_bounds_all_beta (fun _ => 0) (n + 1) (n + 1) hβ.le
  have htPos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have hPowPos : 0 < (Real.tanh β) ^ ((n + 1) * (n + 1)) := pow_pos htPos _
  have hLimPos : 0 < wilsonRectBulkLimit (fun _ => 0) (n + 1) (n + 1) β := lt_of_lt_of_le hPowPos hB.1
  have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (by linarith [Real.log_nonpos hLimPos.le hB.2]) hDenPos.le, ?_⟩
  rw [squareLoopLogArea, div_le_iff₀ hDenPos]
  have hLog := Real.log_le_log hPowPos hB.1
  rw [Real.log_pow, Nat.cast_mul] at hLog
  linarith

lemma squareLoopLogArea_isCoboundedUnder_le {β : ℝ} (hβ : 0 < β) :
    IsCoboundedUnder (· ≤ ·) atTop (squareLoopLogArea β) :=
  isCoboundedUnder_le_of_le atTop (fun n => (squareLoopLogArea_bounds hβ n).1)

lemma squareLoopLogArea_isBoundedUnder_le {β : ℝ} (hβ : 0 < β) :
    IsBoundedUnder (· ≤ ·) atTop (squareLoopLogArea β) :=
  isBoundedUnder_of ⟨-Real.log (Real.tanh β), fun n => (squareLoopLogArea_bounds hβ n).2⟩

lemma squareLoopLogArea_isBoundedUnder_ge {β : ℝ} (hβ : 0 < β) :
    IsBoundedUnder (· ≥ ·) atTop (squareLoopLogArea β) :=
  isBoundedUnder_of ⟨0, fun n => (squareLoopLogArea_bounds hβ n).1⟩

lemma squareLoopLogArea_isCoboundedUnder_ge {β : ℝ} (hβ : 0 < β) :
    IsCoboundedUnder (· ≥ ·) atTop (squareLoopLogArea β) :=
  isCoboundedUnder_ge_of_le atTop (fun n => (squareLoopLogArea_bounds hβ n).2)

/-- Universal bounds `0 ≤ stringTensionLower4D β ≤ stringTensionUpper4D β ≤ -log(tanh β)`. -/
lemma stringTension4D_bounds {β : ℝ} (hβ : 0 < β) :
    0 ≤ stringTensionLower4D β ∧
    stringTensionLower4D β ≤ stringTensionUpper4D β ∧
    stringTensionUpper4D β ≤ -Real.log (Real.tanh β) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_liminf_of_le (squareLoopLogArea_isCoboundedUnder_ge hβ)
      (Eventually.of_forall fun n => (squareLoopLogArea_bounds hβ n).1)
  · exact liminf_le_limsup (squareLoopLogArea_isBoundedUnder_le hβ) (squareLoopLogArea_isBoundedUnder_ge hβ)
  · exact limsup_le_of_le (squareLoopLogArea_isCoboundedUnder_le hβ)
      (Eventually.of_forall fun n => (squareLoopLogArea_bounds hβ n).2)

/-- Pointwise antitone monotonicity of `squareLoopLogArea` in `β > 0` (from GKS-II). -/
lemma squareLoopLogArea_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (n : ℕ) :
    squareLoopLogArea β₂ n ≤ squareLoopLogArea β₁ n := by
  have hB1 := wilsonRectBulkLimit_bounds_all_beta (fun _ => 0) (n + 1) (n + 1) hβ₁.le
  have hPos1 : 0 < wilsonRectBulkLimit (fun _ => 0) (n + 1) (n + 1) β₁ :=
    lt_of_lt_of_le (pow_pos (tanh_pos_of_pos hβ₁) _) hB1.1
  have hMono := wilsonRectBulkLimit_mono_beta (fun _ => 0) (n + 1) (n + 1) hβ₁.le hLe
  have hLog := Real.log_le_log hPos1 hMono
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **GKS-II String-Tension Monotonicity:** Both `stringTensionLower4D` and `stringTensionUpper4D`
are monotone non-increasing on `(0, ∞)`. -/
theorem stringTensionLower4D_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    stringTensionLower4D β₂ ≤ stringTensionLower4D β₁ :=
  liminf_le_liminf (Eventually.of_forall fun n => squareLoopLogArea_antitone hβ₁ hLe n)
    (squareLoopLogArea_isBoundedUnder_ge (lt_of_lt_of_le hβ₁ hLe))
    (squareLoopLogArea_isCoboundedUnder_ge hβ₁)

theorem stringTensionUpper4D_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    stringTensionUpper4D β₂ ≤ stringTensionUpper4D β₁ :=
  limsup_le_limsup (Eventually.of_forall fun n => squareLoopLogArea_antitone hβ₁ hLe n)
    (squareLoopLogArea_isCoboundedUnder_le (lt_of_lt_of_le hβ₁ hLe))
    (squareLoopLogArea_isBoundedUnder_le hβ₁)

/-- For `β > 0`, `stringTensionUpper4D β = 0` iff the string-tension limit exists and equals `0`. -/
theorem tendsto_squareLoopLogArea_zero_iff {β : ℝ} (hβ : 0 < β) :
    stringTensionUpper4D β = 0 ↔ Tendsto (squareLoopLogArea β) atTop (nhds 0) := by
  constructor
  · intro h0
    have hB := stringTension4D_bounds hβ
    have hLinf : stringTensionLower4D β = 0 := le_antisymm (hB.2.1.trans_eq h0) hB.1
    exact tendsto_of_le_liminf_of_limsup_le (by rw [← stringTensionLower4D, hLinf])
      (by rw [← stringTensionUpper4D, h0])
      (squareLoopLogArea_isBoundedUnder_le hβ) (squareLoopLogArea_isBoundedUnder_ge hβ)
  · intro hT; exact hT.limsup_eq

/-! ### 2. Confined Positive Lower Bound, Deconfined Vanishing & Explicit Witnesses -/

/-- Confined-phase lower bound on the bulk string tension (`0 < β`, `2^46 * tanh β < 1`). -/
theorem confined_stringTensionLower4D_ge {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    thermoStringTension β ≤ stringTensionLower4D β := by
  have hPrefPos : 0 < thermoAreaPrefactor β := thermoAreaPrefactor_pos hβ hHighT
  have hBound : ∀ n : ℕ, thermoStringTension β - Real.log (thermoAreaPrefactor β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      squareLoopLogArea β n := fun n => by
    have hA := tendsto_wilsonRectBulk_centeredBox (fun _ => 0) (n + 1) (n + 1) (by omega) (by omega) hβ hHighT
    have hLimPos : 0 < wilsonRectBulkLimit (fun _ => 0) (n + 1) (n + 1) β := lt_of_lt_of_le hA.2.1 hA.2.2.1
    have hLog := Real.log_le_log hLimPos hA.2.2.2
    rw [Real.log_mul hPrefPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
    have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [squareLoopLogArea, sub_le_iff_le_add, ← add_div, le_div_iff₀ hDenPos]
    nlinarith
  have hLimLhs : Tendsto (fun n : ℕ => thermoStringTension β - Real.log (thermoAreaPrefactor β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      atTop (nhds (thermoStringTension β)) := by
    have hGrow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨⌈max b 0⌉₊, fun n hn => by
        have h1 : b ≤ (n : ℝ) := le_trans (le_max_left _ _) ((Nat.le_ceil _).trans (by exact_mod_cast hn))
        have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        have h3 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
        nlinarith⟩
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hGrow)
  have hGe : liminf (fun n : ℕ => thermoStringTension β - Real.log (thermoAreaPrefactor β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) atTop ≤
      stringTensionLower4D β :=
    liminf_le_liminf (Eventually.of_forall hBound)
      (hLimLhs.isBoundedUnder_ge) (squareLoopLogArea_isCoboundedUnder_ge hβ)
  rwa [hLimLhs.liminf_eq] at hGe

/-- Deconfined-phase exact vanishing of both `stringTensionLower4D` and `stringTensionUpper4D`. -/
theorem deconfined_stringTension4D_eq_zero {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    stringTensionLower4D β = 0 ∧ stringTensionUpper4D β = 0 ∧ Tendsto (squareLoopLogArea β) atTop (nhds 0) := by
  have hT : Tendsto (squareLoopLogArea β) atTop (nhds 0) := deconfined_string_tension_vanishes (fun _ => 0) hLarge
  exact ⟨hT.liminf_eq, hT.limsup_eq, hT⟩

/-- Non-vacuous explicit numeric witness for the large-`β` deconfined window: `β = 20`. -/
theorem deconf4D_window_inhabited :
    (0 : ℝ) < 20 ∧ (2 : ℝ) ^ 34 * Real.exp (-2 * (20 : ℝ)) < 1 ∧ deconfPerimCoeff 20 < 1 := by
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
    calc (2 : ℝ) ^ 40 ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) h2le 40
      _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
  have hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * (20 : ℝ)) < 1 := by
    have hExp : Real.exp (-2 * (20 : ℝ)) = (Real.exp 40)⁻¹ := by rw [← Real.exp_neg]; norm_num
    rw [hExp, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 40)]
    have hLt : (2 : ℝ) ^ 34 < (2 : ℝ) ^ 40 := by norm_num
    linarith
  have hPerim : deconfPerimCoeff 20 < 1 := by
    have ⟨hq1, _, _, _, _⟩ := deconf_window_bounds hLarge
    set q : ℝ := (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * (20 : ℝ))
    have hC : deconfPerimCoeff 20 = 8 * q / (1 - q) := rfl
    rw [hC, div_lt_one (by linarith)]; linarith
  exact ⟨by norm_num, hLarge, hPerim⟩

/-! ### 3. Single Sharp Critical Threshold `β_c ∈ [1 / 2^48, 20]` & Master Phase-Transition Theorem -/

/-- The unique critical coupling `β_c = sup { β > 0 | stringTensionUpper4D β > 0 }`. -/
noncomputable def criticalCoupling4D : ℝ :=
  sSup { β : ℝ | 0 < β ∧ 0 < stringTensionUpper4D β }

/-- **Single Sharp Critical Threshold Theorem:** `β_c ∈ [1 / 2^48, 20]` separates the
confined regime (`0 < β < β_c`, positive upper string tension) from the deconfined regime
(`β > β_c`, exact vanishing of the infinite-volume string tension limit). -/
theorem criticalCoupling4D_sharp_threshold :
    (1 : ℝ) / 2 ^ 48 ≤ criticalCoupling4D ∧ criticalCoupling4D ≤ 20 ∧
    (∀ β : ℝ, 0 < β → β < criticalCoupling4D → 0 < stringTensionUpper4D β) ∧
    (∀ β : ℝ, criticalCoupling4D < β →
      stringTensionLower4D β = 0 ∧ stringTensionUpper4D β = 0 ∧ Tendsto (squareLoopLogArea β) atTop (nhds 0)) := by
  set S : Set ℝ := { β : ℝ | 0 < β ∧ 0 < stringTensionUpper4D β }
  have hSmallIn : (1 : ℝ) / 2 ^ 48 ∈ S := by
    have ⟨hβ, hHT⟩ := bulk4D_window_inhabited
    have hPos := thermoStringTension_pos hβ hHT
    have hLow := confined_stringTensionLower4D_ge hβ hHT
    have hB := stringTension4D_bounds hβ
    exact ⟨hβ, lt_of_lt_of_le (lt_of_lt_of_le hPos hLow) hB.2.1⟩
  have hUb20 : ∀ β ∈ S, β ≤ 20 := fun β hβS => by
    by_contra hGt; push Not at hGt
    have hAnti := stringTensionUpper4D_antitone (by norm_num : (0 : ℝ) < 20) hGt.le
    have hZero := (deconfined_stringTension4D_eq_zero deconf4D_window_inhabited.2.1).2.1
    linarith [hβS.2]
  have hBdd : BddAbove S := ⟨20, hUb20⟩
  have hNe : S.Nonempty := ⟨(1 : ℝ) / 2 ^ 48, hSmallIn⟩
  have hLo : (1 : ℝ) / 2 ^ 48 ≤ criticalCoupling4D := le_csSup hBdd hSmallIn
  have hHi : criticalCoupling4D ≤ 20 := csSup_le hNe hUb20
  refine ⟨hLo, hHi, ?_, ?_⟩
  · intro β hβPos hβLt
    obtain ⟨β', hβ'S, hLt'⟩ := exists_lt_of_lt_csSup hNe hβLt
    exact lt_of_lt_of_le hβ'S.2 (stringTensionUpper4D_antitone hβPos hLt'.le)
  · intro β hβGt
    have hβPos : 0 < β := lt_trans (lt_of_lt_of_le bulk4D_window_inhabited.1 hLo) hβGt
    have hNotS : β ∉ S := fun hMem => not_lt_of_ge (le_csSup hBdd hMem) hβGt
    have hB := stringTension4D_bounds hβPos
    have hUp0 : stringTensionUpper4D β = 0 := le_antisymm (by
      by_contra hPos; push Not at hPos; exact hNotS ⟨hβPos, hPos⟩) (hB.1.trans hB.2.1)
    have hLow0 : stringTensionLower4D β = 0 := le_antisymm (hB.2.1.trans_eq hUp0) hB.1
    exact ⟨hLow0, hUp0, (tendsto_squareLoopLogArea_zero_iff hβPos).mp hUp0⟩

/-- **4D Pure `ℤ₂` Lattice Gauge Theory Confinement–Deconfinement Phase Transition Master Theorem:**
On the exact same 4D pure `ℤ₂` Wilson lattice gauge theory (`wilsonRectBulkExpect` /
`wilsonRectBulkLimit`):
1. Unconditional `ℤ⁴` bulk limit existence, exhaustion independence, `ℤ⁴` translation invariance,
   and coupling monotonicity for EVERY `β ≥ 0`.
2. Non-vacuous confined phase (`0 < β`, `2^46 * tanh β < 1`, witnessed by `β = 1/2^48`): uniform
   area law and strictly positive bulk string tension `≥ thermoStringTension β > 0`.
3. Non-vacuous deconfined phase (`2^34 * exp(-2β) < 1`, witnessed by `β = 20`): unconditional
   finite-volume lower bound, pure hypercube/box perimeter law, pure bulk perimeter law
   `exp (-deconfPerimCoeff β * 2(R + T)) ≤ W_∞ ≤ 1`, `deconfPerimCoeff β → 0`, and vanishing
   bulk string tension.
4. Single sharp critical threshold `β_c = criticalCoupling4D ∈ [1 / 2^48, 20]` separating
   positive upper string tension (`∀ β ∈ (0, β_c)`) from exact vanishing string tension (`∀ β > β_c`). -/
theorem z2_d4_confinement_deconfinement_phase_transition_master :
    -- (1) Unconditional bulk limit, exhaustion independence, translation invariance & coupling monotonicity (∀ β ≥ 0)
    (∀ (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)), IsExhaustionZ4 loSeq LSeq →
      ∀ (v₀ : SiteZ4) (R T : ℕ) {β : ℝ}, 0 ≤ β →
        Tendsto (fun k => wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β) atTop
          (nhds (wilsonRectBulkLimit v₀ R T β))) ∧
    (∀ (v₀ w : SiteZ4) (R T : ℕ) {β : ℝ}, 0 ≤ β →
      wilsonRectBulkLimit (shiftSiteZ4 w v₀) R T β = wilsonRectBulkLimit v₀ R T β) ∧
    (∀ (v₀ : SiteZ4) (R T : ℕ) {β₁ β₂ : ℝ}, 0 ≤ β₁ → β₁ ≤ β₂ →
      wilsonRectBulkLimit v₀ R T β₁ ≤ wilsonRectBulkLimit v₀ R T β₂) ∧
    -- (2) Confined phase: uniform area law & strictly positive string tension (witness β = 1/2^48)
    (0 < (1 : ℝ) / 2 ^ 48 ∧ (2 : ℝ) ^ 46 * Real.tanh ((1 : ℝ) / 2 ^ 48) < 1 ∧
      0 < stringTensionLower4D ((1 : ℝ) / 2 ^ 48)) ∧
    (∀ {β : ℝ}, 0 < β → (2 : ℝ) ^ 46 * Real.tanh β < 1 →
      0 < thermoStringTension β ∧ thermoStringTension β ≤ stringTensionLower4D β ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T → RectInBox lo L v₀ R T →
        wilsonRectBulkExpect lo L v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ))) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        wilsonRectBulkLimit v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)))) ∧
    -- (3) Deconfined phase: pure perimeter law & vanishing string tension (witness β = 20)
    ((2 : ℝ) ^ 34 * Real.exp (-2 * (20 : ℝ)) < 1 ∧ deconfPerimCoeff 20 < 1 ∧
      stringTensionUpper4D 20 = 0) ∧
    Tendsto deconfPerimCoeff atTop (nhds 0) ∧
    (∀ {β : ℝ}, (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1 →
      0 < deconfPerimCoeff β ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T → RectInBox lo L v₀ R T →
        R * T ≤ (L 2 + 1) * (L 3 + 1) →
        Real.exp (-(2 * deconfPerimCoeff β) * (2 * (R + T : ℝ))) ≤ wilsonRectBulkExpect lo L v₀ R T β) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ),
        Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ))) ≤ wilsonRectBulkLimit v₀ R T β ∧
        wilsonRectBulkLimit v₀ R T β ≤ 1) ∧
      Tendsto (squareLoopLogArea β) atTop (nhds 0)) ∧
    -- (4) Single sharp critical threshold β_c ∈ [1/2^48, 20]
    ((1 : ℝ) / 2 ^ 48 ≤ criticalCoupling4D ∧ criticalCoupling4D ≤ 20 ∧
      (∀ β : ℝ, 0 < β → β < criticalCoupling4D → 0 < stringTensionUpper4D β) ∧
      (∀ β : ℝ, criticalCoupling4D < β →
        stringTensionLower4D β = 0 ∧ stringTensionUpper4D β = 0 ∧ Tendsto (squareLoopLogArea β) atTop (nhds 0))) := by
  refine ⟨fun loSeq LSeq hEx v₀ R T {_β} hβ => tendsto_wilsonRectBulk_arbitrary_exhaustion_all_beta loSeq LSeq hEx v₀ R T hβ,
    fun v₀ w R T {_β} hβ => wilsonRectBulkLimit_translation_invariant_all_beta v₀ w R T hβ,
    fun v₀ R T {_β₁ _β₂} hβ₁ hLe => wilsonRectBulkLimit_mono_beta v₀ R T hβ₁ hLe,
    ⟨bulk4D_window_inhabited.1, bulk4D_window_inhabited.2,
      lt_of_lt_of_le (thermoStringTension_pos bulk4D_window_inhabited.1 bulk4D_window_inhabited.2)
        (confined_stringTensionLower4D_ge bulk4D_window_inhabited.1 bulk4D_window_inhabited.2)⟩,
    fun hβ hHT => ⟨thermoStringTension_pos hβ hHT, confined_stringTensionLower4D_ge hβ hHT,
      fun lo L v₀ R T hR1 hT1 hIn => (wilsonRectBulkExpect_area_law lo L v₀ R T hR1 hT1 hIn hβ hHT).2,
      fun v₀ R T hR1 hT1 => (tendsto_wilsonRectBulk_centeredBox v₀ R T hR1 hT1 hβ hHT).2.2.2⟩,
    ⟨deconf4D_window_inhabited.2.1, deconf4D_window_inhabited.2.2,
      (deconfined_stringTension4D_eq_zero deconf4D_window_inhabited.2.1).2.1⟩,
    tendsto_deconfPerimCoeff_zero,
    fun hLarge => ⟨(deconf_window_bounds hLarge).2.2.1,
      fun lo L v₀ R T hR1 hT1 hIn hTrans => wilsonRectBulkExpect_perimeter_law lo L v₀ R T hR1 hT1 hIn hTrans hLarge,
      fun v₀ R T => wilsonRectBulkLimit_perimeter_law v₀ R T hLarge,
      (deconfined_stringTension4D_eq_zero hLarge).2.2⟩,
    criticalCoupling4D_sharp_threshold⟩

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
