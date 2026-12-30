/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DTorusFreeEnergy
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdAreaLaw
import SymmetryPhysics.LatticeGauge.U1Deconfinement.U1DeconfinementMaster

/-!
# 4D `ℤ_N` Villain Lattice Gauge Theory: Exact All-`N` Self-Duality and Three-Range Structure

Unifies the exact all-`N`, all-`β` self-duality (`β ↔ β*_N := N² / (4π² β)`, self-dual coupling
`β_sd(N) := N / (2π)`) and the Fröhlich–Spencer three-range structure of 4D `ℤ_N` Villain lattice
gauge theory (`N ≥ 1`, with three strictly separated ranges of `β` for `N ≥ 1069`):

1. **Exact All-`N`, All-`β` Self-Duality (Torus, Free Box, and Cold Box):**
   - Exact infinite-volume free-energy self-duality
     `znFreeEnergy N β - znFreeEnergy N (znDualBeta N β) = 3 * log(N / (2π β))`, vanishing
     identically at `β = znSelfDualBeta N = N / (2π)`, realized along free-BC boxes, cold-BC boxes,
     and periodic 4-tori `T⁴(L)` (with twisted sectors tracked by `znTorusZ_twist_coboundary_inv`
     and `znTorusZ_twisted_le_untwisted`, and box boundary surface terms tracked by
     `znTorusZ_box_sandwich`).
   - Exact finite-box and infinite-volume free-BC Wilson ↔ cold-BC 't Hooft duality:
     `znColdBulkThooft N β v₀ q R T = znFreeBulkWilson N (znDualBeta N β) v₀ q R T`.
2. **Infinite-Volume String Tensions and Boundary-Condition Monotonicity:**
   - Defines free-BC Wilson (`znFreeWilsonLowerStringTension`, `znFreeWilsonUpperStringTension`),
     cold-BC Wilson (`znColdWilsonLowerStringTension`, `znColdWilsonUpperStringTension`), and
     cold-BC 't Hooft (`znColdThooftLowerStringTension`, `znColdThooftUpperStringTension`) string
     tensions on `ℤ⁴`, naming the boundary condition explicitly on every theorem.
   - Proves exact ordering `0 ≤ σ_W^{cold} ≤ σ_W^{free} ≤ σ_W^{U(1)} ≤ q² / (2β)`, exact
     string-tension duality `σ_V^{cold}(β) = σ_W^{free}(β*_N)`, and coupling monotonicity
     (Wilson antitone, 't Hooft monotone non-decreasing).
3. **Three Strictly Separated Ranges of `β` on the SAME Cold Boundary Condition (`N ≥ 1069`):**
   - For every `N ≥ 1069` (explicitly NOT sharp!) and every charge/flux `q : ℤ` with
     `(q : ZMod N) ≠ 0`, BOTH electric Wilson and magnetic 't Hooft string tensions are proved on
     the **same cold boundary condition** in each of three disjoint nonempty ranges of `β`:
     - **Range 1 (`0 < β ≤ 1 / 210`):** electric area law (`1 / (4β) ≤ σ_W^{cold}(β, q)`) and
       magnetic perimeter law (`σ_V^{cold}(β, q) = 0`).
     - **Range 2 (`170 ≤ β ≤ N² / (4π² · 170)`, containing `β_sd(N) = N / (2π)`):** BOTH electric
       and magnetic string tensions vanish (`σ_W^{cold}(β, q) = 0` and `σ_V^{cold}(β, q) = 0`).
     - **Range 3 (`210 * N² / (4π²) ≤ β`):** electric perimeter law (`σ_W^{cold}(β, q) = 0`) and
       magnetic area law (`1 / (4 β*_N) ≤ σ_V^{cold}(β, q)`).

**Scope and terminology notes:**
- The threshold `N₀ = 1069` is an explicit rigorous bound obtained by combining the `U(1)`
  comparison (`β ≥ 170`) with exact self-duality (`β*_N ≥ 170`); it is **not sharp**.
- This theorem establishes **three strictly separated ranges of `β`** (it does NOT prove that there
  are "exactly two phase transitions", nor does it classify transition order).
- Vanishing of both electric and magnetic string tensions (`σ_W = 0`, `σ_V = 0`) in Range 2 is
  strictly weaker than proving a Coulomb phase with algebraic `1 / r` potential or massless photon;
  we do NOT claim a proved `1 / r` Coulomb power law here.
- Pure 4D `ℤ_N` gauge theory has no Higgs field; Range 3 is referred to as the electric perimeter /
  magnetic area-law (magnetically confined) regime rather than a "Higgs phase".
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Infinite-Volume String Tensions (Explicitly Named by Boundary Condition) -/

/-- Normalized `-log (znFreeBulkWilson N β 0 q (n + 1) (n + 1)) / (n + 1)²` sequence (free BC). -/
def znFreeSquareLoopLogArea (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) (n : ℕ) : ℝ :=
  -Real.log (znFreeBulkWilson N β (fun _ => 0) q (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

def znFreeWilsonLowerStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  liminf (znFreeSquareLoopLogArea N β q) atTop

def znFreeWilsonUpperStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  limsup (znFreeSquareLoopLogArea N β q) atTop

/-- Normalized `-log (znColdBulkWilson N β 0 q (n + 1) (n + 1)) / (n + 1)²` sequence (cold BC). -/
def znColdSquareLoopLogArea (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) (n : ℕ) : ℝ :=
  -Real.log (znColdBulkWilson N β (fun _ => 0) q (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

def znColdWilsonLowerStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  liminf (znColdSquareLoopLogArea N β q) atTop

def znColdWilsonUpperStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  limsup (znColdSquareLoopLogArea N β q) atTop

/-- Normalized `-log (znColdBulkThooft N β 0 q (n + 1) (n + 1)) / (n + 1)²` sequence (cold BC). -/
def znColdThooftSquareLoopLogArea (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) (n : ℕ) : ℝ :=
  -Real.log (znColdBulkThooft N β (fun _ => 0) q (n + 1) (n + 1)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

def znColdThooftLowerStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  liminf (znColdThooftSquareLoopLogArea N β q) atTop

def znColdThooftUpperStringTension (N : ℕ) [NeZero N] (β : ℝ) (q : ℤ) : ℝ :=
  limsup (znColdThooftSquareLoopLogArea N β q) atTop

/-- Exact pointwise duality for normalized log-area sequences: cold-BC 't Hooft at `β` equals
free-BC Wilson at `β*_N = znDualBeta N β`. -/
lemma znColdThooftSquareLoopLogArea_eq_free_dual (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (n : ℕ) :
    znColdThooftSquareLoopLogArea N β q n = znFreeSquareLoopLogArea N (znDualBeta N β) q n := by
  unfold znColdThooftSquareLoopLogArea znFreeSquareLoopLogArea
  rw [znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ]

/-- **Exact Infinite-Volume String-Tension Self-Duality (`∀ N ≥ 1`, `∀ β > 0`, all `q : ℤ`):**
Cold-BC 't Hooft string tension at `β` equals free-BC Wilson string tension at `β*_N`. -/
theorem znColdThooftStringTension_eq_free_dual (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    znColdThooftLowerStringTension N β q = znFreeWilsonLowerStringTension N (znDualBeta N β) q ∧
    znColdThooftUpperStringTension N β q = znFreeWilsonUpperStringTension N (znDualBeta N β) q := by
  have hFun : znColdThooftSquareLoopLogArea N β q = znFreeSquareLoopLogArea N (znDualBeta N β) q :=
    funext fun n => znColdThooftSquareLoopLogArea_eq_free_dual N hβ q n
  simp [znColdThooftLowerStringTension, znColdThooftUpperStringTension,
    znFreeWilsonLowerStringTension, znFreeWilsonUpperStringTension, hFun]

/-- Pointwise universal ordering `0 ≤ cold ≤ free ≤ U(1) ≤ q² / (2 β)` on normalized log-area
sequences for all `N ≥ 1`, `β > 0`, `q : ℤ`, `n : ℕ`. -/
lemma znSquareLoopLogArea_ordering (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) (n : ℕ) :
    0 ≤ znColdSquareLoopLogArea N β q n ∧
    znColdSquareLoopLogArea N β q n ≤ znFreeSquareLoopLogArea N β q n ∧
    znFreeSquareLoopLogArea N β q n ≤ u1SquareLoopLogArea β q n ∧
    u1SquareLoopLogArea β q n ≤ (q : ℝ) ^ 2 / (2 * β) := by
  have hU1B := u1VillainBulkWilson_bounds (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ
  have hDom := u1VillainBulkWilson_le_znFreeBulkWilson N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ
  have hFC := znFreeBulkWilson_le_znColdBulkWilson N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ
  have hU1Pos : 0 < u1VillainBulkWilson β (fun _ => 0) q (n + 1) (n + 1) :=
    lt_of_lt_of_le (Real.exp_pos _) hU1B.1
  have hFreePos : 0 < znFreeBulkWilson N β (fun _ => 0) q (n + 1) (n + 1) :=
    lt_of_lt_of_le hU1Pos hDom.1
  have hColdPos : 0 < znColdBulkWilson N β (fun _ => 0) q (n + 1) (n + 1) :=
    lt_of_lt_of_le hFreePos hFC.1
  have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (by linarith [Real.log_nonpos hColdPos.le hFC.2]) hDenPos.le,
    div_le_div_of_nonneg_right (by linarith [Real.log_le_log hFreePos hFC.1]) hDenPos.le,
    div_le_div_of_nonneg_right (by linarith [Real.log_le_log hU1Pos hDom.1]) hDenPos.le,
    (u1SquareLoopLogArea_bounds hβ q n).2⟩

private lemma znFree_bdd (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (znFreeSquareLoopLogArea N β q) ∧
    IsBoundedUnder (· ≤ ·) atTop (znFreeSquareLoopLogArea N β q) ∧
    IsBoundedUnder (· ≥ ·) atTop (znFreeSquareLoopLogArea N β q) ∧
    IsCoboundedUnder (· ≥ ·) atTop (znFreeSquareLoopLogArea N β q) := by
  have hB : ∀ n, 0 ≤ znFreeSquareLoopLogArea N β q n ∧ znFreeSquareLoopLogArea N β q n ≤ (q : ℝ) ^ 2 / (2 * β) :=
    fun n => let h := znSquareLoopLogArea_ordering N hβ q n; ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩
  exact ⟨isCoboundedUnder_le_of_le atTop fun n => (hB n).1,
    isBoundedUnder_of ⟨(q : ℝ) ^ 2 / (2 * β), fun n => (hB n).2⟩,
    isBoundedUnder_of ⟨0, fun n => (hB n).1⟩,
    isCoboundedUnder_ge_of_le atTop fun n => (hB n).2⟩

private lemma znCold_bdd (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (znColdSquareLoopLogArea N β q) ∧
    IsBoundedUnder (· ≤ ·) atTop (znColdSquareLoopLogArea N β q) ∧
    IsBoundedUnder (· ≥ ·) atTop (znColdSquareLoopLogArea N β q) ∧
    IsCoboundedUnder (· ≥ ·) atTop (znColdSquareLoopLogArea N β q) := by
  have hB : ∀ n, 0 ≤ znColdSquareLoopLogArea N β q n ∧ znColdSquareLoopLogArea N β q n ≤ (q : ℝ) ^ 2 / (2 * β) :=
    fun n => let h := znSquareLoopLogArea_ordering N hβ q n; ⟨h.1, h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  exact ⟨isCoboundedUnder_le_of_le atTop fun n => (hB n).1,
    isBoundedUnder_of ⟨(q : ℝ) ^ 2 / (2 * β), fun n => (hB n).2⟩,
    isBoundedUnder_of ⟨0, fun n => (hB n).1⟩,
    isCoboundedUnder_ge_of_le atTop fun n => (hB n).2⟩

/-- Universal string-tension bounds and free/cold/`U(1)` ordering (`∀ N ≥ 1`, `∀ β > 0`, all `q : ℤ`). -/
theorem znWilsonStringTension_ordering (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    0 ≤ znColdWilsonLowerStringTension N β q ∧
    znColdWilsonLowerStringTension N β q ≤ znColdWilsonUpperStringTension N β q ∧
    znColdWilsonLowerStringTension N β q ≤ znFreeWilsonLowerStringTension N β q ∧
    znColdWilsonUpperStringTension N β q ≤ znFreeWilsonUpperStringTension N β q ∧
    znFreeWilsonLowerStringTension N β q ≤ znFreeWilsonUpperStringTension N β q ∧
    znFreeWilsonUpperStringTension N β q ≤ u1UpperStringTension β q := by
  have hC := znCold_bdd N hβ q
  have hF := znFree_bdd N hβ q
  refine ⟨le_liminf_of_le hC.2.2.2 (Eventually.of_forall fun n => (znSquareLoopLogArea_ordering N hβ q n).1),
    liminf_le_limsup hC.2.1 hC.2.2.1,
    liminf_le_liminf (Eventually.of_forall fun n => (znSquareLoopLogArea_ordering N hβ q n).2.1) hC.2.2.1 hF.2.2.2,
    limsup_le_limsup (Eventually.of_forall fun n => (znSquareLoopLogArea_ordering N hβ q n).2.1) hC.1 hF.2.1,
    liminf_le_limsup hF.2.1 hF.2.2.1,
    limsup_le_limsup (Eventually.of_forall fun n => (znSquareLoopLogArea_ordering N hβ q n).2.2.1) hF.1
      (u1SquareLoopLogArea_isBoundedUnder_le hβ q)⟩

/-- Coupling `β`-monotonicity of free-BC and cold-BC Wilson string tensions (antitone in `β > 0`). -/
theorem znWilsonStringTension_antitone (N : ℕ) [NeZero N] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂)
    (q : ℤ) :
    znFreeWilsonUpperStringTension N β₂ q ≤ znFreeWilsonUpperStringTension N β₁ q ∧
    znColdWilsonUpperStringTension N β₂ q ≤ znColdWilsonUpperStringTension N β₁ q := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  have hF : ∀ n, znFreeSquareLoopLogArea N β₂ q n ≤ znFreeSquareLoopLogArea N β₁ q n := fun n => by
    have hPos := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _)
      (u1VillainBulkWilson_bounds (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁).1)
      (u1VillainBulkWilson_le_znFreeBulkWilson N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁).1
    have hM := znFreeBulkWilson_mono_beta N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁ hLe
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log hPos hM]) (by positivity)
  have hC : ∀ n, znColdSquareLoopLogArea N β₂ q n ≤ znColdSquareLoopLogArea N β₁ q n := fun n => by
    have hPos := lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _)
      (u1VillainBulkWilson_bounds (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁).1)
      (u1VillainBulkWilson_le_znFreeBulkWilson N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁).1)
      (znFreeBulkWilson_le_znColdBulkWilson N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁).1
    have hM := znColdBulkWilson_mono_beta N (fun _ => 0) q (n + 1) (n + 1) (by omega) (by omega) hβ₁ hLe
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log hPos hM]) (by positivity)
  exact ⟨limsup_le_limsup (Eventually.of_forall hF) (znFree_bdd N hβ₂ q).1 (znFree_bdd N hβ₁ q).2.1,
    limsup_le_limsup (Eventually.of_forall hC) (znCold_bdd N hβ₂ q).1 (znCold_bdd N hβ₁ q).2.1⟩

/-- Coupling `β`-monotonicity of cold-BC 't Hooft string tension (monotone non-decreasing in `β > 0`). -/
theorem znColdThooftUpperStringTension_mono (N : ℕ) [NeZero N] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hLe : β₁ ≤ β₂) (q : ℤ) :
    znColdThooftUpperStringTension N β₁ q ≤ znColdThooftUpperStringTension N β₂ q := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  rw [(znColdThooftStringTension_eq_free_dual N hβ₁ q).2,
    (znColdThooftStringTension_eq_free_dual N hβ₂ q).2]
  exact (znWilsonStringTension_antitone N (znDualBeta_pos (N := N) hβ₂)
    (znDualBeta_antitone (N := N) hβ₁ hLe) q).1

lemma tendsto_znFreeSquareLoopLogArea_zero_iff (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    znFreeWilsonUpperStringTension N β q = 0 ↔ Tendsto (znFreeSquareLoopLogArea N β q) atTop (nhds 0) := by
  constructor
  · intro h0
    have hO := znWilsonStringTension_ordering N hβ q
    have hF := znFree_bdd N hβ q
    have hLinf : znFreeWilsonLowerStringTension N β q = 0 :=
      le_antisymm (hO.2.2.2.2.1.trans_eq h0) (hO.1.trans hO.2.2.1)
    exact tendsto_of_le_liminf_of_limsup_le (by rw [← znFreeWilsonLowerStringTension, hLinf])
      (by rw [← znFreeWilsonUpperStringTension, h0]) hF.2.1 hF.2.2.1
  · intro hT; exact hT.limsup_eq

lemma tendsto_znColdSquareLoopLogArea_zero_iff (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    znColdWilsonUpperStringTension N β q = 0 ↔ Tendsto (znColdSquareLoopLogArea N β q) atTop (nhds 0) := by
  constructor
  · intro h0
    have hO := znWilsonStringTension_ordering N hβ q
    have hC := znCold_bdd N hβ q
    have hLinf : znColdWilsonLowerStringTension N β q = 0 :=
      le_antisymm (hO.2.1.trans_eq h0) hO.1
    exact tendsto_of_le_liminf_of_limsup_le (by rw [← znColdWilsonLowerStringTension, hLinf])
      (by rw [← znColdWilsonUpperStringTension, h0]) hC.2.1 hC.2.2.1
  · intro hT; exact hT.limsup_eq

/-! ### 2. Small-`β` Area Law, Large-`β` Perimeter Law, and Dual 't Hooft Regimes -/

/-- **Small-`β` Positive Wilson String Tension on BOTH Cold and Free BC (`0 < β ≤ 1 / 210`,
`(q : ZMod N) ≠ 0`):** `1 / (4 * β) ≤ σ_W^{cold}(β, q) ≤ σ_W^{free}(β, q)`. -/
theorem zn_small_beta_wilson_stringTension_ge (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (hSmall : β ≤ 1 / 210) {q : ℤ} (hq : (q : ZMod N) ≠ 0) :
    1 / (4 * β) ≤ znColdWilsonLowerStringTension N β q ∧
    znColdWilsonLowerStringTension N β q ≤ znFreeWilsonLowerStringTension N β q := by
  have hColdGe : 1 / (4 * β) ≤ znColdWilsonLowerStringTension N β q := by
    refine le_liminf_of_le (znCold_bdd N hβ q).2.2.2 (Eventually.of_forall fun n => ?_)
    have hA := znColdBulkWilson_area_law N hβ hSmall (fun _ => 0) hq (n + 1) (n + 1) (by omega) (by omega)
    have hLog := Real.log_le_log hA.1 hA.2
    rw [Real.log_exp, Nat.cast_mul] at hLog
    have hDenPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [znColdSquareLoopLogArea, le_div_iff₀ hDenPos]; linarith
  exact ⟨hColdGe, (znWilsonStringTension_ordering N hβ q).2.2.1⟩

/-- **Large-`β` Perimeter Law and Vanishing Wilson String Tension on BOTH Free and Cold BC
(`170 ≤ β`, ALL charges `q : ℤ`, ALL `N ≥ 1`):**
obtained immediately from the `U(1) ≤ ℤ_N` Ginibre comparison (`u1VillainBulkWilson_le_znFreeBulkWilson`)
and Free ≤ Cold monotonicity (`znFreeBulkWilson_le_znColdBulkWilson`). -/
theorem zn_large_beta_wilson_stringTension_eq_zero (N : ℕ) [NeZero N] {β : ℝ} (hβ : 170 ≤ β)
    (q : ℤ) :
    znFreeWilsonLowerStringTension N β q = 0 ∧
    znFreeWilsonUpperStringTension N β q = 0 ∧
    Tendsto (znFreeSquareLoopLogArea N β q) atTop (nhds 0) ∧
    znColdWilsonLowerStringTension N β q = 0 ∧
    znColdWilsonUpperStringTension N β q = 0 ∧
    Tendsto (znColdSquareLoopLogArea N β q) atTop (nhds 0) ∧
    (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
        znFreeBulkWilson N β v₀ q R T ∧
      znFreeBulkWilson N β v₀ q R T ≤ znColdBulkWilson N β v₀ q R T ∧
      znColdBulkWilson N β v₀ q R T ≤ 1) := by
  have hβPos : 0 < β := by linarith
  have hO := znWilsonStringTension_ordering N hβPos q
  have hU1Zero := (u1_large_beta_stringTension_eq_zero hβ q).2.1
  have hFreeUp0 : znFreeWilsonUpperStringTension N β q = 0 :=
    le_antisymm (hO.2.2.2.2.2.trans_eq hU1Zero) ((hO.1.trans hO.2.2.1).trans hO.2.2.2.2.1)
  have hFreeLow0 : znFreeWilsonLowerStringTension N β q = 0 :=
    le_antisymm (hO.2.2.2.2.1.trans_eq hFreeUp0) (hO.1.trans hO.2.2.1)
  have hColdUp0 : znColdWilsonUpperStringTension N β q = 0 :=
    le_antisymm (hO.2.2.2.1.trans_eq hFreeUp0) (hO.1.trans hO.2.1)
  have hColdLow0 : znColdWilsonLowerStringTension N β q = 0 :=
    le_antisymm (hO.2.1.trans_eq hColdUp0) hO.1
  refine ⟨hFreeLow0, hFreeUp0, (tendsto_znFreeSquareLoopLogArea_zero_iff N hβPos q).mp hFreeUp0,
    hColdLow0, hColdUp0, (tendsto_znColdSquareLoopLogArea_zero_iff N hβPos q).mp hColdUp0,
    fun v₀ R T hR hT => ?_⟩
  have hP := u1VillainBulkWilson_perimeter_law hβ v₀ q R T hR hT
  have hDom := u1VillainBulkWilson_le_znFreeBulkWilson N v₀ q R T hR hT hβPos
  have hFC := znFreeBulkWilson_le_znColdBulkWilson N v₀ q R T hR hT hβPos
  exact ⟨hP.1.trans hDom.1, hFC.1, hFC.2⟩

/-- **Small-`β` Vanishing Cold-BC 't Hooft String Tension (`0 < β ≤ znDualBeta N 170`, ALL `q : ℤ`):**
dual of `zn_large_beta_wilson_stringTension_eq_zero`. -/
theorem zn_small_beta_coldThooft_stringTension_eq_zero (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (hSmall : β ≤ znDualBeta N 170) (q : ℤ) :
    znColdThooftLowerStringTension N β q = 0 ∧
    znColdThooftUpperStringTension N β q = 0 ∧
    Tendsto (znColdThooftSquareLoopLogArea N β q) atTop (nhds 0) := by
  have hDualGe : 170 ≤ znDualBeta N β := by
    have hAnti := znDualBeta_antitone (N := N) hβ hSmall
    rwa [znDualBeta_involutive (N := N) (by norm_num : (0 : ℝ) < 170)] at hAnti
  have hFree := zn_large_beta_wilson_stringTension_eq_zero N hDualGe q
  have hEq := znColdThooftStringTension_eq_free_dual N hβ q
  have hFun : znColdThooftSquareLoopLogArea N β q = znFreeSquareLoopLogArea N (znDualBeta N β) q :=
    funext fun n => znColdThooftSquareLoopLogArea_eq_free_dual N hβ q n
  exact ⟨hEq.1.trans hFree.1, hEq.2.trans hFree.2.1, hFun ▸ hFree.2.2.1⟩

/-- **Large-`β` Positive Cold-BC 't Hooft String Tension (`znDualBeta N (1 / 210) ≤ β`,
`(q : ZMod N) ≠ 0`):** dual of `zn_small_beta_wilson_stringTension_ge`. -/
theorem zn_large_beta_coldThooft_stringTension_ge (N : ℕ) [NeZero N] {β : ℝ}
    (hLarge : znDualBeta N (1 / 210) ≤ β) {q : ℤ} (hq : (q : ZMod N) ≠ 0) :
    1 / (4 * znDualBeta N β) ≤ znColdThooftLowerStringTension N β q := by
  have hβPos : 0 < β := lt_of_lt_of_le (znDualBeta_pos (N := N) (by norm_num : (0 : ℝ) < 1 / 210)) hLarge
  have hDualPos : 0 < znDualBeta N β := znDualBeta_pos (N := N) hβPos
  have hDualSmall : znDualBeta N β ≤ 1 / 210 := by
    have hAnti := znDualBeta_antitone (N := N) (znDualBeta_pos (N := N) (by norm_num : (0 : ℝ) < 1 / 210)) hLarge
    rwa [znDualBeta_involutive (N := N) (by norm_num : (0 : ℝ) < 1 / 210)] at hAnti
  rw [(znColdThooftStringTension_eq_free_dual N hβPos q).1]
  have hG := zn_small_beta_wilson_stringTension_ge N hDualPos hDualSmall hq
  exact hG.1.trans hG.2

/-! ### 3. Critical Couplings & Three Strictly Separated Ranges of `β` (`N ≥ 1069`, NOT Sharp) -/

/-- Free-BC electric critical coupling `β_c^{free}(N, q) := sup { β > 0 | σ_W^{free, upper}(β, q) > 0 }`. -/
def znFreeWilsonCriticalCoupling (N : ℕ) [NeZero N] (q : ℤ) : ℝ :=
  sSup { β : ℝ | 0 < β ∧ 0 < znFreeWilsonUpperStringTension N β q }

/-- Cold-BC electric critical coupling `β_c^{cold}(N, q) := sup { β > 0 | σ_W^{cold, upper}(β, q) > 0 }`. -/
def znColdWilsonCriticalCoupling (N : ℕ) [NeZero N] (q : ℤ) : ℝ :=
  sSup { β : ℝ | 0 < β ∧ 0 < znColdWilsonUpperStringTension N β q }

/-- Cold-BC magnetic critical coupling `β_m^{cold}(N, q) := inf { β > 0 | σ_V^{cold, upper}(β, q) > 0 }`. -/
def znColdThooftCriticalCoupling (N : ℕ) [NeZero N] (q : ℤ) : ℝ :=
  sInf { β : ℝ | 0 < β ∧ 0 < znColdThooftUpperStringTension N β q }

/-- Uniform enclosures `1 / 210 ≤ β_c^{cold}(N, q) ≤ β_c^{free}(N, q) ≤ 170` and
`znDualBeta N 170 ≤ β_m^{cold}(N, q) ≤ znDualBeta N (1 / 210)` for every `(q : ZMod N) ≠ 0`. -/
theorem znCriticalCoupling_enclosures (N : ℕ) [NeZero N] {q : ℤ} (hq : (q : ZMod N) ≠ 0) :
    (1 : ℝ) / 210 ≤ znColdWilsonCriticalCoupling N q ∧
    znColdWilsonCriticalCoupling N q ≤ znFreeWilsonCriticalCoupling N q ∧
    znFreeWilsonCriticalCoupling N q ≤ 170 ∧
    znDualBeta N 170 ≤ znColdThooftCriticalCoupling N q ∧
    znColdThooftCriticalCoupling N q ≤ znDualBeta N (1 / 210) := by
  set SC : Set ℝ := { β : ℝ | 0 < β ∧ 0 < znColdWilsonUpperStringTension N β q }
  set SF : Set ℝ := { β : ℝ | 0 < β ∧ 0 < znFreeWilsonUpperStringTension N β q }
  set SV : Set ℝ := { β : ℝ | 0 < β ∧ 0 < znColdThooftUpperStringTension N β q }
  have h1210Pos : (0 : ℝ) < 1 / 210 := by norm_num
  have hInC : (1 : ℝ) / 210 ∈ SC := by
    have hLow := (zn_small_beta_wilson_stringTension_ge N h1210Pos le_rfl hq).1
    have hO := znWilsonStringTension_ordering N h1210Pos q
    exact ⟨h1210Pos, lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (1 / 210))) hLow) hO.2.1⟩
  have hSubCF : SC ⊆ SF := fun β hβ =>
    ⟨hβ.1, lt_of_lt_of_le hβ.2 (znWilsonStringTension_ordering N hβ.1 q).2.2.2.1⟩
  have hUbF : ∀ β ∈ SF, β ≤ 170 := fun β hβ => by
    by_contra hGt; push Not at hGt
    have hAnti := (znWilsonStringTension_antitone N (by norm_num : (0 : ℝ) < 170) hGt.le q).1
    have hZ := (zn_large_beta_wilson_stringTension_eq_zero N le_rfl q).2.1
    linarith [hβ.2]
  have hBddF : BddAbove SF := ⟨170, hUbF⟩
  have hBddC : BddAbove SC := ⟨170, fun β hβ => hUbF β (hSubCF hβ)⟩
  have hInV : znDualBeta N (1 / 210) ∈ SV := by
    have hPos := znDualBeta_pos (N := N) h1210Pos
    have hLow := zn_large_beta_coldThooft_stringTension_ge N le_rfl hq
    have hEq := znColdThooftStringTension_eq_free_dual N hPos q
    have hO := znWilsonStringTension_ordering N (znDualBeta_pos (N := N) hPos) q
    have hLowPos : 0 < 1 / (4 * znDualBeta N (znDualBeta N (1 / 210))) := by
      have := znDualBeta_pos (N := N) hPos; positivity
    exact ⟨hPos, by rw [hEq.2]; exact lt_of_lt_of_le (lt_of_lt_of_le hLowPos (hEq.1 ▸ hLow)) hO.2.2.2.2.1⟩
  have hLbV : ∀ β ∈ SV, znDualBeta N 170 ≤ β := fun β hβ => by
    by_contra hLt; push Not at hLt
    have hZ := (zn_small_beta_coldThooft_stringTension_eq_zero N hβ.1 hLt.le q).2.1
    linarith [hβ.2]
  refine ⟨le_csSup hBddC hInC, csSup_le_csSup hBddF ⟨(1 : ℝ) / 210, hInC⟩ hSubCF,
    csSup_le ⟨(1 : ℝ) / 210, hSubCF hInC⟩ hUbF,
    le_csInf ⟨znDualBeta N (1 / 210), hInV⟩ hLbV,
    csInf_le ⟨znDualBeta N 170, hLbV⟩ hInV⟩

/-- **Threshold Ordering for `N ≥ 1069` (explicitly NOT sharp):**
`1 / 210 < 170 < znSelfDualBeta N < znDualBeta N 170 < znDualBeta N (1 / 210)`. -/
theorem zn_three_range_threshold_ineqs {N : ℕ} (hN : 1069 ≤ N) :
    (1 : ℝ) / 210 < 170 ∧
    (170 : ℝ) < znSelfDualBeta N ∧
    znSelfDualBeta N < znDualBeta N 170 ∧
    znDualBeta N 170 < znDualBeta N (1 / 210) := by
  have : NeZero N := ⟨by omega⟩
  have hPiLt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hNReal : (1069 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h170LtSd : (170 : ℝ) < znSelfDualBeta N := by
    unfold znSelfDualBeta
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  have hSdLtDual170 : znSelfDualBeta N < znDualBeta N 170 := by
    unfold znSelfDualBeta znDualBeta
    have hPiPos : 0 < Real.pi := Real.pi_pos
    have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hMul : 170 * (2 * Real.pi) < (N : ℝ) := by nlinarith
    have hFac : 0 < 2 * (N : ℝ) * Real.pi := by positivity
    nlinarith [mul_lt_mul_of_pos_left hMul hFac]
  have hDual170Lt : znDualBeta N 170 < znDualBeta N (1 / 210) := by
    unfold znDualBeta
    have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos Real.pi_pos, sq_pos_of_pos hNPos]
  exact ⟨by norm_num, h170LtSd, hSdLtDual170, hDual170Lt⟩

/-- **Fröhlich–Spencer Three-Range Theorem on the SAME Cold Boundary Condition (`N ≥ 1069`, NOT sharp):**
For every `N ≥ 1069` and every charge/flux `q : ℤ` with `(q : ZMod N) ≠ 0`, BOTH the electric
Wilson string tension `σ_W^{cold}` AND the magnetic 't Hooft string tension `σ_V^{cold}` are proved
on the **same cold boundary condition** across three strictly separated nonempty ranges of `β`:
- **Range 1 (`0 < β ≤ 1 / 210`):** electric area law (`1 / (4β) ≤ σ_W^{cold}`) and magnetic
  perimeter law (`σ_V^{cold} = 0`).
- **Range 2 (`170 ≤ β ≤ znDualBeta N 170`, nonempty and containing `znSelfDualBeta N = N / (2π)`):**
  BOTH electric and magnetic string tensions vanish (`σ_W^{cold} = 0` and `σ_V^{cold} = 0`).
- **Range 3 (`znDualBeta N (1 / 210) ≤ β`):** electric perimeter law (`σ_W^{cold} = 0`) and
  magnetic area law (`1 / (4 β*_N) ≤ σ_V^{cold}`).

(Terminology note: this establishes three strictly separated ranges of `β` with explicit non-sharp
threshold `N₀ = 1069`; it does NOT claim "exactly two phase transitions", a proved `1 / r` Coulomb
power law in Range 2, or a Higgs mechanism in Range 3.) -/
theorem zn_4d_villain_three_ranges_same_cold_bc {N : ℕ} (hN : 1069 ≤ N)
    {q : ℤ} (hq : (q : ZMod N) ≠ 0) :
    letI : NeZero N := ⟨by omega⟩
    -- Strict separation of the three ranges (and self-dual point inside Range 2)
    ((1 : ℝ) / 210 < 170 ∧ 170 < znSelfDualBeta N ∧
      znSelfDualBeta N < znDualBeta N 170 ∧ znDualBeta N 170 < znDualBeta N (1 / 210)) ∧
    -- Range 1 (0 < β ≤ 1 / 210): cold-BC electric area law AND cold-BC magnetic perimeter law
    (∀ {β : ℝ}, 0 < β → β ≤ 1 / 210 →
      1 / (4 * β) ≤ znColdWilsonLowerStringTension N β q ∧
      znColdThooftUpperStringTension N β q = 0 ∧
      Tendsto (znColdThooftSquareLoopLogArea N β q) atTop (nhds 0)) ∧
    -- Range 2 (170 ≤ β ≤ znDualBeta N 170): BOTH cold-BC electric AND cold-BC magnetic string tensions vanish
    (∀ {β : ℝ}, 170 ≤ β → β ≤ znDualBeta N 170 →
      znColdWilsonUpperStringTension N β q = 0 ∧
      Tendsto (znColdSquareLoopLogArea N β q) atTop (nhds 0) ∧
      znColdThooftUpperStringTension N β q = 0 ∧
      Tendsto (znColdThooftSquareLoopLogArea N β q) atTop (nhds 0)) ∧
    -- Range 3 (znDualBeta N (1 / 210) ≤ β): cold-BC electric perimeter law AND cold-BC magnetic area law
    (∀ {β : ℝ}, znDualBeta N (1 / 210) ≤ β →
      znColdWilsonUpperStringTension N β q = 0 ∧
      Tendsto (znColdSquareLoopLogArea N β q) atTop (nhds 0) ∧
      1 / (4 * znDualBeta N β) ≤ znColdThooftLowerStringTension N β q) := by
  have : NeZero N := ⟨by omega⟩
  have hT := zn_three_range_threshold_ineqs hN
  refine ⟨hT, ?_, ?_, ?_⟩
  · intro β hβ hSmall
    have hSmallDual : β ≤ znDualBeta N 170 := by linarith
    have hW := zn_small_beta_wilson_stringTension_ge N hβ hSmall hq
    have hV := zn_small_beta_coldThooft_stringTension_eq_zero N hβ hSmallDual q
    exact ⟨hW.1, hV.2.1, hV.2.2⟩
  · intro β hLo hHi
    have hβPos : 0 < β := by linarith
    have hW := zn_large_beta_wilson_stringTension_eq_zero N hLo q
    have hV := zn_small_beta_coldThooft_stringTension_eq_zero N hβPos hHi q
    exact ⟨hW.2.2.2.2.1, hW.2.2.2.2.2.1, hV.2.1, hV.2.2⟩
  · intro β hLarge
    have hGe170 : 170 ≤ β := by linarith
    have hW := zn_large_beta_wilson_stringTension_eq_zero N hGe170 q
    have hV := zn_large_beta_coldThooft_stringTension_ge N hLarge hq
    exact ⟨hW.2.2.2.2.1, hW.2.2.2.2.2.1, hV⟩

/-! ### 4. Headline Master Theorem & Non-Vacuous Sanity Witnesses -/

/-- **4D `ℤ_N` Villain Lattice Gauge Theory: Exact All-`N` Self-Duality and Three-Range Master Theorem.**

Unites:
1. Exact all-`N`, all-`β` periodic 4-torus (and free/cold box) infinite-volume free-energy
   self-duality `f_N(β) - f_N(β*_N) = 3 log(N / (2π β))` (vanishing at `β_sd(N) = N / (2π)`),
   together with twisted-sector dominance on `T⁴(L)`.
2. Exact all-`N`, all-`β` infinite-volume free-BC Wilson ↔ cold-BC 't Hooft loop and string-tension
   duality, plus unconditional `ℤ⁴` bulk limits on both free and cold boundary conditions.
3. Three strictly separated ranges of `β` on the **same cold boundary condition** for all `N ≥ 1069`
   (explicitly non-sharp) and every charge/flux `q : ℤ` with `(q : ZMod N) ≠ 0`. -/
theorem zn_4d_villain_self_duality_and_three_range_master :
    -- (1) Exact all-N, all-β free-energy self-duality (torus, free, cold) & twisted-sector bound
    (∀ (N : ℕ) [NeZero N] {β : ℝ}, 0 < β →
      znFreeEnergy N β - znFreeEnergy N (znDualBeta N β) = 3 * Real.log ((N : ℝ) / (2 * Real.pi * β)) ∧
      znFreeEnergy N (znSelfDualBeta N) - znFreeEnergy N (znDualBeta N (znSelfDualBeta N)) = 0 ∧
      (∀ (LSeq : ℕ → (Fin 4 → ℕ)) [∀ k μ, NeZero (LSeq k μ)],
        (∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) →
        Tendsto (fun k =>
          Real.log (znTorusZ (LSeq k) N β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) -
          Real.log (znTorusZ (LSeq k) N (znDualBeta N β) 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
          atTop (nhds (3 * Real.log ((N : ℝ) / (2 * Real.pi * β)))))) ∧
    -- (2) Exact all-N, all-β infinite-volume free-BC Wilson ↔ cold-BC 't Hooft duality & ordering
    (∀ (N : ℕ) [NeZero N] {β : ℝ}, 0 < β → ∀ (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      znColdBulkThooft N β v₀ q R T = znFreeBulkWilson N (znDualBeta N β) v₀ q R T ∧
      u1VillainBulkWilson β v₀ q R T ≤ znFreeBulkWilson N β v₀ q R T ∧
      znFreeBulkWilson N β v₀ q R T ≤ znColdBulkWilson N β v₀ q R T ∧
      znColdBulkWilson N β v₀ q R T ≤ 1) ∧
    -- (3) Three strictly separated ranges of β on the SAME cold BC for all N ≥ 1069 (not sharp)
    (∀ {N : ℕ} (hN : 1069 ≤ N) {q : ℤ} (_hq : (q : ZMod N) ≠ 0),
      letI : NeZero N := ⟨by omega⟩
      ((1 : ℝ) / 210 < 170 ∧ 170 < znSelfDualBeta N ∧
        znSelfDualBeta N < znDualBeta N 170 ∧ znDualBeta N 170 < znDualBeta N (1 / 210)) ∧
      (∀ {β : ℝ}, 0 < β → β ≤ 1 / 210 →
        1 / (4 * β) ≤ znColdWilsonLowerStringTension N β q ∧
        znColdThooftUpperStringTension N β q = 0) ∧
      (∀ {β : ℝ}, 170 ≤ β → β ≤ znDualBeta N 170 →
        znColdWilsonUpperStringTension N β q = 0 ∧
        znColdThooftUpperStringTension N β q = 0) ∧
      (∀ {β : ℝ}, znDualBeta N (1 / 210) ≤ β →
        znColdWilsonUpperStringTension N β q = 0 ∧
        1 / (4 * znDualBeta N β) ≤ znColdThooftLowerStringTension N β q)) := by
  refine ⟨fun N _ {_β} hβ =>
      ⟨(znFreeEnergy_self_duality N hβ).1,
       (znFreeEnergy_self_duality N (znSelfDualBeta_pos (N := N))).1.trans (znFreeEnergy_selfDual_shift_zero N),
       fun LSeq _ hGrow => tendsto_znTorusZ_freeEnergy_self_duality N hβ LSeq hGrow⟩,
    fun N _ {_β} hβ v₀ q R T hR hT =>
      ⟨znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ v₀ q R T,
       (u1VillainBulkWilson_le_znFreeBulkWilson N v₀ q R T hR hT hβ).1,
       (znFreeBulkWilson_le_znColdBulkWilson N v₀ q R T hR hT hβ).1,
       (znFreeBulkWilson_le_znColdBulkWilson N v₀ q R T hR hT hβ).2⟩,
    fun {N} hN {q} hq => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have h3 := zn_4d_villain_three_ranges_same_cold_bc hN hq
  exact ⟨h3.1,
    fun hβ hS => ⟨(h3.2.1 hβ hS).1, (h3.2.1 hβ hS).2.1⟩,
    fun hLo hHi => ⟨(h3.2.2.1 hLo hHi).1, (h3.2.2.1 hLo hHi).2.2.1⟩,
    fun hL => ⟨(h3.2.2.2 hL).1, (h3.2.2.2 hL).2.2⟩⟩

/-- **Non-Vacuous Sanity Witnesses (`N = 2`, `N = 3`, and `N = 1069`):**
Explicitly instantiates unit charge `q = 1` at `N = 2` (exact self-duality and small/large-`β`
area/perimeter regimes), `q = 1, 2` at `N = 3`, and the three strictly separated ranges of `β` on
the same cold boundary condition at `N = 1069` (`β₁ = 1 / 210`, `β₂ = znSelfDualBeta 1069`,
`β₃ = znDualBeta 1069 (1 / 210)`). -/
theorem zn_4d_villain_sanity_witness :
    -- N = 2, q = 1: exact self-dual free-energy shift vanishes, small-β cold area law, large-β perimeter law
    (znFreeEnergy 2 (znSelfDualBeta 2) - znFreeEnergy 2 (znDualBeta 2 (znSelfDualBeta 2)) = 0 ∧
      (52 : ℝ) < znColdWilsonLowerStringTension 2 (1 / 210) 1 ∧
      znColdWilsonUpperStringTension 2 170 1 = 0) ∧
    -- N = 3, q = 2 (nonzero mod 3): small-β cold area law and large-β cold 't Hooft area law
    ((52 : ℝ) < znColdWilsonLowerStringTension 3 (1 / 210) 2 ∧
      (52 : ℝ) < znColdThooftLowerStringTension 3 (znDualBeta 3 (1 / 210)) 2) ∧
    -- N = 1069, q = 1: explicit points β₁ = 1/210, β₂ = β_sd(1069), β₃ = β*(1/210) in the 3 cold-BC ranges
    ((52 : ℝ) < znColdWilsonLowerStringTension 1069 (1 / 210) 1 ∧
      znColdThooftUpperStringTension 1069 (1 / 210) 1 = 0 ∧
      znColdWilsonUpperStringTension 1069 (znSelfDualBeta 1069) 1 = 0 ∧
      znColdThooftUpperStringTension 1069 (znSelfDualBeta 1069) 1 = 0 ∧
      znColdWilsonUpperStringTension 1069 (znDualBeta 1069 (1 / 210)) 1 = 0 ∧
      (52 : ℝ) < znColdThooftLowerStringTension 1069 (znDualBeta 1069 (1 / 210)) 1) := by
  have h12 : ((1 : ℤ) : ZMod 2) ≠ 0 := by decide
  have h23 : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide
  have h11069 : ((1 : ℤ) : ZMod 1069) ≠ 0 := by decide
  have h1210 : (0 : ℝ) < 1 / 210 := by norm_num
  have h52 : (52 : ℝ) < 1 / (4 * ((1 : ℝ) / 210)) := by norm_num
  have h2W := (zn_small_beta_wilson_stringTension_ge 2 h1210 le_rfl h12).1
  have h2P := (zn_large_beta_wilson_stringTension_eq_zero 2 le_rfl 1).2.2.2.2.1
  have h3W := (zn_small_beta_wilson_stringTension_ge 3 h1210 le_rfl h23).1
  have h3V := zn_large_beta_coldThooft_stringTension_ge 3 le_rfl h23
  rw [znDualBeta_involutive (N := 3) h1210] at h3V
  have h1069 := zn_4d_villain_three_ranges_same_cold_bc (N := 1069) le_rfl h11069
  have hR1 := h1069.2.1 h1210 le_rfl
  have hR2 := h1069.2.2.1 h1069.1.2.1.le h1069.1.2.2.1.le
  have hR3 := h1069.2.2.2 le_rfl
  have hR3V := hR3.2.2
  rw [znDualBeta_involutive (N := 1069) h1210] at hR3V
  exact ⟨⟨(znFreeEnergy_self_duality 2 (znSelfDualBeta_pos (N := 2))).1.trans (znFreeEnergy_selfDual_shift_zero 2),
      lt_of_lt_of_le h52 h2W, h2P⟩,
    ⟨lt_of_lt_of_le h52 h3W, lt_of_lt_of_le h52 h3V⟩,
    ⟨lt_of_lt_of_le h52 hR1.1, hR1.2.1, hR2.1, hR2.2.2.1, hR3.1, lt_of_lt_of_le h52 hR3V⟩⟩

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
