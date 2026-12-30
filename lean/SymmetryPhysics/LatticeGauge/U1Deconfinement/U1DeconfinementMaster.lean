/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Deconfinement.BulkLimit

/-!
# 4D Compact `U(1)` Villain Lattice Gauge Theory: Infinite-Volume Limit, Area Law, Perimeter Law & Critical Threshold `β_c ∈ [1 / 210, 170]`

Unifies our position- and volume-uniform interior rectangular Wilson-loop bounds
(`InteriorRectLoop.lean`, `InteriorAreaLaw.lean`), Ginibre correlation inequalities (`GinibreBase.lean`,
`GinibreU1.lean`), plaquette-subset and coupling `β`-monotonicity (`VillainSemigroup.lean`,
`VillainMonotonicity.lean`), and unconditional `ℤ⁴` infinite-volume limit (`BulkLimit.lean`) on the
**exact same** 4D compact `U(1)` Villain lattice gauge theory (`u1VillainRectBulkExpect` and
`u1VillainBulkWilson`):

1. **Unconditional `ℤ⁴` Infinite-Volume Rectangular-Loop Limit (`∀ β > 0`):** For expectations of
   rectangular Wilson loops in the `(0, 3)` coordinate plane on finite boxes with free boundary
   conditions, convergence along centered cubes `[-n, n]⁴` and arbitrary finite-box exhaustions
   `IsExhaustionU1`, full `ℤ⁴` translation invariance, universal bounds
   `exp(-(q² R T) / (2 β)) ≤ u1VillainBulkWilson β v₀ q R T ≤ 1`, and coupling monotonicity in
   `β > 0` via Ginibre `G₂` and the exact `S¹` Villain semigroup.
2. **Small-`β` Confining Area Law (`0 < β ≤ 1 / 210`, `q ≠ 0`):**
   Position- and volume-uniform finite- and infinite-volume area law
   `0 < u1VillainBulkWilson β v₀ q R T ≤ exp(-(1 / (4 β)) R T)` and strictly positive infinite-volume
   string tension `1 / (4 β) ≤ u1LowerStringTension β q ≤ u1UpperStringTension β q`.
3. **Large-`β` Perimeter Law & Vanishing String Tension (`170 ≤ β`, all `q : ℤ`):**
   Position- and volume-uniform finite- and infinite-volume perimeter law
   `exp(-((1 / (2 β) + 1) q² · 108 · (2 R + 2 T))) ≤ u1VillainBulkWilson β v₀ q R T ≤ 1` and exact
   vanishing of the infinite-volume string tension (`u1SquareLoopLogArea β q → 0`).
4. **Single Sharp Critical Threshold `β_c ∈ [1 / 210, 170]`:**
   By antitone monotonicity of `u1UpperStringTension β q` in `β > 0`, `u1CriticalCoupling q`
   (`q ≠ 0`) lies in `[1 / 210, 170]` and separates strictly positive upper string tension
   (`∀ β ∈ (0, β_c)`) from exact vanishing string tension (`∀ β > β_c`).

**Scope note:** The infinite-volume limit proved here is specifically for expectations of
rectangular Wilson loops in one coordinate plane (the `(0, 3)` plane), taken along finite boxes
with free boundary conditions. Limits for other observables, independence of the boundary
condition, transition order (first-order vs continuous), the exact numerical value of `β_c`, and
the existence of a massless excitation / algebraic `1 / r` decay of a correlation function are
NOT proved here.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.U1D4SpinWave SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Infinite-Volume String Tension & Antitone Monotonicity in `β > 0` -/

/-- Normalized `-log (u1VillainBulkWilson β 0 q (n + 1) (n + 1)) / (n + 1)²` sequence on `ℤ⁴`. -/
def u1SquareLoopLogArea (β : ℝ) (q : ℤ) (n : ℕ) : ℝ :=
  -Real.log (u1VillainBulkWilson β (fun _ => 0) q (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

/-- Lower infinite-volume string tension `liminf_{n → ∞} -log W_∞(n + 1, n + 1) / (n + 1)²`. -/
def u1LowerStringTension (β : ℝ) (q : ℤ) : ℝ :=
  liminf (u1SquareLoopLogArea β q) atTop

/-- Upper infinite-volume string tension `limsup_{n → ∞} -log W_∞(n + 1, n + 1) / (n + 1)²`. -/
def u1UpperStringTension (β : ℝ) (q : ℤ) : ℝ :=
  limsup (u1SquareLoopLogArea β q) atTop

/-- Universal bounds `0 ≤ u1SquareLoopLogArea β q n ≤ q² / (2 β)` for all `β > 0`. -/
lemma u1SquareLoopLogArea_bounds {β : ℝ} (hβ : 0 < β) (q : ℤ) (n : ℕ) :
    0 ≤ u1SquareLoopLogArea β q n ∧ u1SquareLoopLogArea β q n ≤ (q : ℝ) ^ 2 / (2 * β) := by
  have hB := u1VillainBulkWilson_bounds (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ
  have hLimPos : 0 < u1VillainBulkWilson β (fun _ => 0) q (n + 1) (n + 1) :=
    lt_of_lt_of_le (Real.exp_pos _) hB.1
  have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (by linarith [Real.log_nonpos hLimPos.le hB.2]) hDenPos.le, ?_⟩
  rw [u1SquareLoopLogArea, div_le_iff₀ hDenPos]
  have hLog := Real.log_le_log (Real.exp_pos _) hB.1
  rw [Real.log_exp, Nat.cast_mul] at hLog
  have hEq : (q : ℝ) ^ 2 / (2 * β) * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      (q : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / (2 * β) := by ring
  linarith

lemma u1SquareLoopLogArea_isCoboundedUnder_le {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (u1SquareLoopLogArea β q) :=
  isCoboundedUnder_le_of_le atTop (fun n => (u1SquareLoopLogArea_bounds hβ q n).1)

lemma u1SquareLoopLogArea_isBoundedUnder_le {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsBoundedUnder (· ≤ ·) atTop (u1SquareLoopLogArea β q) :=
  isBoundedUnder_of ⟨(q : ℝ) ^ 2 / (2 * β), fun n => (u1SquareLoopLogArea_bounds hβ q n).2⟩

lemma u1SquareLoopLogArea_isBoundedUnder_ge {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsBoundedUnder (· ≥ ·) atTop (u1SquareLoopLogArea β q) :=
  isBoundedUnder_of ⟨0, fun n => (u1SquareLoopLogArea_bounds hβ q n).1⟩

lemma u1SquareLoopLogArea_isCoboundedUnder_ge {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsCoboundedUnder (· ≥ ·) atTop (u1SquareLoopLogArea β q) :=
  isCoboundedUnder_ge_of_le atTop (fun n => (u1SquareLoopLogArea_bounds hβ q n).2)

/-- Universal bounds `0 ≤ u1LowerStringTension β q ≤ u1UpperStringTension β q ≤ q² / (2 β)`. -/
lemma u1StringTension_bounds {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    0 ≤ u1LowerStringTension β q ∧
    u1LowerStringTension β q ≤ u1UpperStringTension β q ∧
    u1UpperStringTension β q ≤ (q : ℝ) ^ 2 / (2 * β) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_liminf_of_le (u1SquareLoopLogArea_isCoboundedUnder_ge hβ q)
      (Eventually.of_forall fun n => (u1SquareLoopLogArea_bounds hβ q n).1)
  · exact liminf_le_limsup (u1SquareLoopLogArea_isBoundedUnder_le hβ q)
      (u1SquareLoopLogArea_isBoundedUnder_ge hβ q)
  · exact limsup_le_of_le (u1SquareLoopLogArea_isCoboundedUnder_le hβ q)
      (Eventually.of_forall fun n => (u1SquareLoopLogArea_bounds hβ q n).2)

/-- Pointwise antitone monotonicity of `u1SquareLoopLogArea` in `β > 0`. -/
lemma u1SquareLoopLogArea_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (q : ℤ) (n : ℕ) :
    u1SquareLoopLogArea β₂ q n ≤ u1SquareLoopLogArea β₁ q n := by
  have hB1 := u1VillainBulkWilson_bounds (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁
  have hPos1 : 0 < u1VillainBulkWilson β₁ (fun _ => 0) q (n + 1) (n + 1) :=
    lt_of_lt_of_le (Real.exp_pos _) hB1.1
  have hMono := u1VillainBulkWilson_mono_beta (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁ hLe
  have hLog := Real.log_le_log hPos1 hMono
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **String-Tension Monotonicity:** Both `u1LowerStringTension` and `u1UpperStringTension` are
monotone non-increasing on `(0, ∞)`. -/
theorem u1LowerStringTension_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (q : ℤ) :
    u1LowerStringTension β₂ q ≤ u1LowerStringTension β₁ q :=
  liminf_le_liminf (Eventually.of_forall fun n => u1SquareLoopLogArea_antitone hβ₁ hLe q n)
    (u1SquareLoopLogArea_isBoundedUnder_ge (lt_of_lt_of_le hβ₁ hLe) q)
    (u1SquareLoopLogArea_isCoboundedUnder_ge hβ₁ q)

theorem u1UpperStringTension_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (q : ℤ) :
    u1UpperStringTension β₂ q ≤ u1UpperStringTension β₁ q :=
  limsup_le_limsup (Eventually.of_forall fun n => u1SquareLoopLogArea_antitone hβ₁ hLe q n)
    (u1SquareLoopLogArea_isCoboundedUnder_le (lt_of_lt_of_le hβ₁ hLe) q)
    (u1SquareLoopLogArea_isBoundedUnder_le hβ₁ q)

theorem tendsto_u1SquareLoopLogArea_zero_iff {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    u1UpperStringTension β q = 0 ↔ Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0) := by
  constructor
  · intro h0
    have hB := u1StringTension_bounds hβ q
    have hLinf : u1LowerStringTension β q = 0 := le_antisymm (hB.2.1.trans_eq h0) hB.1
    exact tendsto_of_le_liminf_of_limsup_le (by rw [← u1LowerStringTension, hLinf])
      (by rw [← u1UpperStringTension, h0])
      (u1SquareLoopLogArea_isBoundedUnder_le hβ q) (u1SquareLoopLogArea_isBoundedUnder_ge hβ q)
  · intro hT; exact hT.limsup_eq

/-! ### 2. Small-`β` Positive String Tension & Large-`β` Vanishing String Tension -/

/-- Small-`β` infinite-volume string-tension lower bound (`0 < β ≤ 1 / 210`, `q ≠ 0`):
`1 / (4 * β) ≤ u1LowerStringTension β q`. -/
theorem u1_small_beta_stringTension_ge {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210)
    {q : ℤ} (hq : q ≠ 0) :
    1 / (4 * β) ≤ u1LowerStringTension β q := by
  refine le_liminf_of_le (u1SquareLoopLogArea_isCoboundedUnder_ge hβ q) (Eventually.of_forall fun n => ?_)
  have hA := u1VillainBulkWilson_area_law hβ hSmall (fun _ => 0) hq (n + 1) (n + 1) (by omega) (by omega)
  have hLog := Real.log_le_log hA.1 hA.2
  rw [Real.log_exp, Nat.cast_mul] at hLog
  have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  rw [u1SquareLoopLogArea, le_div_iff₀ hDenPos]
  linarith

/-- Large-`β` exact vanishing of the infinite-volume string tension (`170 ≤ β`, all `q : ℤ`). -/
theorem u1_large_beta_stringTension_eq_zero {β : ℝ} (hβ : 170 ≤ β) (q : ℤ) :
    u1LowerStringTension β q = 0 ∧ u1UpperStringTension β q = 0 ∧
      Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0) := by
  have hβPos : 0 < β := by linarith
  let C : ℝ := (1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * 4
  have hUpper : Tendsto (fun n : ℕ => C / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hT : Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n => (u1SquareLoopLogArea_bounds hβPos q n).1)
      (Eventually.of_forall fun n => ?_)
    have hP := u1VillainBulkWilson_perimeter_law hβ (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega)
    have hLog := Real.log_le_log (Real.exp_pos _) hP.1
    rw [Real.log_exp] at hLog
    have hnPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hNegLe : -Real.log (u1VillainBulkWilson β (fun _ => 0) q (n + 1) (n + 1)) ≤
        C * ((n + 1 : ℕ) : ℝ) := by dsimp only [C]; linarith
    calc u1SquareLoopLogArea β q n
        ≤ (C * ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hNegLe (by positivity)
      _ = C / ((n + 1 : ℕ) : ℝ) := by field_simp [hnPos.ne']
  exact ⟨hT.liminf_eq, hT.limsup_eq, hT⟩

/-! ### 3. Single Sharp Critical Threshold `β_c ∈ [1 / 210, 170]` & Master Theorem -/

/-- The unique critical coupling `β_c(q) = sup { β > 0 | u1UpperStringTension β q > 0 }`. -/
def u1CriticalCoupling (q : ℤ) : ℝ :=
  sSup { β : ℝ | 0 < β ∧ 0 < u1UpperStringTension β q }

/-- **Single Sharp Critical Threshold Theorem:** For every nonzero charge `q ≠ 0`,
`u1CriticalCoupling q ∈ [1 / 210, 170]` separates strictly positive upper string tension
(`∀ β ∈ (0, β_c)`) from exact vanishing infinite-volume string tension (`∀ β > β_c`). -/
theorem u1CriticalCoupling_sharp_threshold {q : ℤ} (hq : q ≠ 0) :
    (1 : ℝ) / 210 ≤ u1CriticalCoupling q ∧ u1CriticalCoupling q ≤ 170 ∧
    (∀ β : ℝ, 0 < β → β < u1CriticalCoupling q → 0 < u1UpperStringTension β q) ∧
    (∀ β : ℝ, u1CriticalCoupling q < β →
      u1LowerStringTension β q = 0 ∧ u1UpperStringTension β q = 0 ∧
        Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0)) := by
  set S : Set ℝ := { β : ℝ | 0 < β ∧ 0 < u1UpperStringTension β q }
  have hSmallIn : (1 : ℝ) / 210 ∈ S := by
    have hβ : (0 : ℝ) < 1 / 210 := by norm_num
    have hLow := u1_small_beta_stringTension_ge hβ le_rfl hq
    have hB := u1StringTension_bounds hβ q
    exact ⟨hβ, lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (1 / 210))) hLow) hB.2.1⟩
  have hUb : ∀ β ∈ S, β ≤ 170 := fun β hβS => by
    by_contra hGt; push Not at hGt
    have hAnti := u1UpperStringTension_antitone (by norm_num : (0 : ℝ) < 170) hGt.le q
    have hZero := (u1_large_beta_stringTension_eq_zero le_rfl q).2.1
    linarith [hβS.2]
  have hBdd : BddAbove S := ⟨170, hUb⟩
  have hNe : S.Nonempty := ⟨(1 : ℝ) / 210, hSmallIn⟩
  have hLo : (1 : ℝ) / 210 ≤ u1CriticalCoupling q := le_csSup hBdd hSmallIn
  have hHi : u1CriticalCoupling q ≤ 170 := csSup_le hNe hUb
  refine ⟨hLo, hHi, ?_, ?_⟩
  · intro β hβPos hβLt
    obtain ⟨β', hβ'S, hLt'⟩ := exists_lt_of_lt_csSup hNe hβLt
    exact lt_of_lt_of_le hβ'S.2 (u1UpperStringTension_antitone hβPos hLt'.le q)
  · intro β hβGt
    have hβPos : 0 < β := lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 210) hLo) hβGt
    have hNotS : β ∉ S := fun hMem => not_lt_of_ge (le_csSup hBdd hMem) hβGt
    have hB := u1StringTension_bounds hβPos q
    have hUp0 : u1UpperStringTension β q = 0 := le_antisymm (by
      by_contra hPos; push Not at hPos; exact hNotS ⟨hβPos, hPos⟩) (hB.1.trans hB.2.1)
    have hLow0 : u1LowerStringTension β q = 0 := le_antisymm (hB.2.1.trans_eq hUp0) hB.1
    exact ⟨hLow0, hUp0, (tendsto_u1SquareLoopLogArea_zero_iff hβPos q).mp hUp0⟩

/-- **4D Compact `U(1)` Villain Lattice Gauge Theory: Infinite-Volume Limit, Area Law, Perimeter Law
& Single Sharp Critical Threshold Master Theorem.**

On the exact same 4D compact `U(1)` Villain lattice gauge theory (`u1VillainRectBulkExpect` and
`u1VillainBulkWilson`):
1. Unconditional `ℤ⁴` infinite-volume limit for expectations of `(0, 3)`-plane rectangular Wilson
   loops in free-BC boxes for EVERY `β > 0`, arbitrary box-exhaustion independence, full `ℤ⁴`
   translation invariance, and coupling monotonicity in `β > 0`.
2. Position- and volume-uniform finite-box and infinite-volume small-`β` area law
   (`0 < β ≤ 1 / 210`, `q ≠ 0`) with strictly positive bulk string tension `≥ 1 / (4 β)`.
3. Position- and volume-uniform finite-box and infinite-volume large-`β` perimeter law
   (`170 ≤ β`, all `q : ℤ`) with exact vanishing bulk string tension (`u1SquareLoopLogArea → 0`).
4. For every `q ≠ 0`, a single sharp critical threshold `β_c = u1CriticalCoupling q ∈ [1 / 210, 170]`
   separating positive upper string tension (`0 < β < β_c`) from zero string tension (`β > β_c`).

(Scope note: the infinite-volume limit is for rectangular Wilson-loop expectations in the `(0, 3)`
coordinate plane with free boundary conditions; limits for other observables, boundary-condition
independence, transition order, the exact numerical value of `β_c`, and the existence of a massless
excitation / algebraic `1 / r` decay are NOT proved here.) -/
theorem u1_d4_villain_deconfinement_phase_transition_master :
    -- (1) Unconditional ℤ⁴ bulk limit, exhaustion independence, translation invariance & β-monotonicity (∀ β > 0)
    (∀ (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)), IsExhaustionU1 loSeq LSeq →
      ∀ (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ {β : ℝ}, 0 < β →
        Tendsto (fun k => u1VillainRectBulkExpect (loSeq k) (LSeq k) v₀ q R T β) atTop
          (nhds (u1VillainBulkWilson β v₀ q R T))) ∧
    (∀ (v₀ w : SiteZ4U1) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ {β : ℝ}, 0 < β →
      u1VillainBulkWilson β (shiftSite w v₀) q R T = u1VillainBulkWilson β v₀ q R T) ∧
    (∀ (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ →
      u1VillainBulkWilson β₁ v₀ q R T ≤ u1VillainBulkWilson β₂ v₀ q R T) ∧
    -- (2) Small-β confining area law (0 < β ≤ 1 / 210, q ≠ 0): finite-box & infinite-volume
    (∀ {β : ℝ}, 0 < β → β ≤ 1 / 210 → ∀ {q : ℤ}, q ≠ 0 →
      1 / (4 * β) ≤ u1LowerStringTension β q ∧
      (∀ (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ), InteriorRectValid L x₀ R T →
        0 < (boxVillainWilsonExpect L β q (boxInteriorRectLoopCurrent L x₀ R T)).re ∧
        (boxVillainWilsonExpect L β q (boxInteriorRectLoopCurrent L x₀ R T)).re ≤
          Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))) ∧
      (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        0 < u1VillainBulkWilson β v₀ q R T ∧
        u1VillainBulkWilson β v₀ q R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)))) ∧
    -- (3) Large-β perimeter law & vanishing string tension (170 ≤ β, all q : ℤ): finite-box & infinite-volume
    (∀ {β : ℝ}, 170 ≤ β → ∀ (q : ℤ),
      Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0) ∧
      (∀ (N : ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ), 2 ≤ N → InteriorRectValid (isoL N) x₀ R T →
        Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
          (boxVillainWilsonExpect (isoL N) β q (boxInteriorRectLoopCurrent (isoL N) x₀ R T)).re ∧
        (boxVillainWilsonExpect (isoL N) β q (boxInteriorRectLoopCurrent (isoL N) x₀ R T)).re ≤ 1) ∧
      (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
          u1VillainBulkWilson β v₀ q R T ∧
        u1VillainBulkWilson β v₀ q R T ≤ 1)) ∧
    -- (4) Single sharp critical threshold β_c(q) ∈ [1 / 210, 170] for every q ≠ 0
    (∀ {q : ℤ}, q ≠ 0 →
      (1 : ℝ) / 210 ≤ u1CriticalCoupling q ∧ u1CriticalCoupling q ≤ 170 ∧
      (∀ β : ℝ, 0 < β → β < u1CriticalCoupling q → 0 < u1UpperStringTension β q) ∧
      (∀ β : ℝ, u1CriticalCoupling q < β →
        u1LowerStringTension β q = 0 ∧ u1UpperStringTension β q = 0 ∧
          Tendsto (u1SquareLoopLogArea β q) atTop (nhds 0))) :=
  ⟨fun loSeq LSeq hEx v₀ q R T hR hT {_β} hβ =>
      tendsto_u1VillainRectBulk_arbitrary_exhaustion loSeq LSeq hEx v₀ q R T hR hT hβ,
    fun v₀ w q R T hR hT {_β} hβ =>
      u1VillainBulkWilson_translation_invariant v₀ w q R T hR hT hβ,
    fun v₀ q R T hR hT {_β₁ _β₂} hβ₁ hLe =>
      u1VillainBulkWilson_mono_beta v₀ q R T hR hT hβ₁ hLe,
    fun hβ hSmall _q hq =>
      ⟨u1_small_beta_stringTension_ge hβ hSmall hq,
       fun L x₀ R T hV => boxVillain_interiorRect_area_law hβ hSmall hq L x₀ R T hV,
       fun v₀ R T hR hT => u1VillainBulkWilson_area_law hβ hSmall v₀ hq R T hR hT⟩,
    fun hβ q =>
      ⟨(u1_large_beta_stringTension_eq_zero hβ q).2.2,
       fun N x₀ R T hN hV => boxVillain_interiorRect_perimeter_law hβ q N x₀ R T hN hV,
       fun v₀ R T hR hT => u1VillainBulkWilson_perimeter_law hβ v₀ q R T hR hT⟩,
    fun hq => u1CriticalCoupling_sharp_threshold hq⟩

/-- **Concrete Non-Vacuous Sanity-Check Witness:**
Instantiates an interior `1 × 1` loop at `x₀ = (1, 1, 1, 1)` inside `Λ_4 = [0, 3]⁴`,
the infinite-volume bulk expectation at `β = 1 / 1000` (area-law regime) and `β = 170`
(perimeter-law regime), and the charge-1 critical coupling `u1CriticalCoupling 1 ∈ [1 / 210, 170]`. -/
theorem u1_d4_villain_deconfinement_witness :
    (0 < (boxVillainWilsonExpect (isoL 4) (1 / 1000) 1
        (boxInteriorRectLoopCurrent (isoL 4) (fun _ => 1) 1 1)).re ∧
      (boxVillainWilsonExpect (isoL 4) (1 / 1000) 1
        (boxInteriorRectLoopCurrent (isoL 4) (fun _ => 1) 1 1)).re ≤ Real.exp (-250)) ∧
    (Real.exp (-434) ≤ (boxVillainWilsonExpect (isoL 4) 170 1
        (boxInteriorRectLoopCurrent (isoL 4) (fun _ => 1) 1 1)).re ∧
      (boxVillainWilsonExpect (isoL 4) 170 1
        (boxInteriorRectLoopCurrent (isoL 4) (fun _ => 1) 1 1)).re ≤ 1) ∧
    (0 < u1VillainBulkWilson (1 / 1000) (fun _ => 0) 1 1 1 ∧
      u1VillainBulkWilson (1 / 1000) (fun _ => 0) 1 1 1 ≤ Real.exp (-250)) ∧
    (Real.exp (-434) ≤ u1VillainBulkWilson 170 (fun _ => 0) 1 1 1 ∧
      u1VillainBulkWilson 170 (fun _ => 0) 1 1 1 ≤ 1) ∧
    (250 ≤ u1LowerStringTension (1 / 1000) 1 ∧ u1UpperStringTension 170 1 = 0 ∧
      (1 : ℝ) / 210 ≤ u1CriticalCoupling 1 ∧ u1CriticalCoupling 1 ≤ 170) := by
  have hV : InteriorRectValid (isoL 4) (fun _ => 1) 1 1 := by
    refine ⟨by omega, ?_, ?_, ?_, by omega, ?_⟩ <;> simp [isoL]
  have hFinConf := boxVillain_interiorRect_area_law (β := 1 / 1000) (by norm_num) (by norm_num)
    (q := 1) one_ne_zero (isoL 4) (fun _ => 1) 1 1 hV
  have hFinPerim := boxVillain_interiorRect_perimeter_law (β := 170) (by norm_num) (q := 1)
    4 (fun _ => 1) 1 1 (by omega) hV
  have hBulkConf := u1VillainBulkWilson_area_law (β := 1 / 1000) (by norm_num) (by norm_num)
    (fun _ => 0) (q := 1) one_ne_zero 1 1 (by omega) (by omega)
  have hBulkPerim := u1VillainBulkWilson_perimeter_law (β := 170) (by norm_num)
    (fun _ => 0) (q := 1) 1 1 (by omega) (by omega)
  have hSigLow := u1_small_beta_stringTension_ge (β := 1 / 1000) (by norm_num) (by norm_num) (q := 1) one_ne_zero
  have hSigZero := (u1_large_beta_stringTension_eq_zero (β := 170) le_rfl 1).2.1
  have hCrit := u1CriticalCoupling_sharp_threshold (q := 1) one_ne_zero
  refine ⟨⟨hFinConf.1, hFinConf.2.trans_eq (by congr 1; norm_num)⟩,
    ⟨le_trans (Real.exp_le_exp.mpr (by norm_num)) hFinPerim.1, hFinPerim.2⟩,
    ⟨hBulkConf.1, hBulkConf.2.trans_eq (by congr 1; norm_num)⟩,
    ⟨le_trans (Real.exp_le_exp.mpr (by norm_num)) hBulkPerim.1, hBulkPerim.2⟩,
    ⟨le_trans (by norm_num) hSigLow, hSigZero, hCrit.1, hCrit.2.1⟩⟩

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
