/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.GUTThresholdUnification.ProtonDecayThresholds

/-!
# Exact Threshold Unification Linear Solver and Multi-Scale LP Bounds

Provides the exact 1-loop threshold-splitting and two-scale unification linear solver together with
universal multi-scale mass-hierarchy LP theorems across all `SU(5)` scalar sectors:

1. **Exact 2×2 Threshold Solver (`solveThresholdSplit`, `solveThresholdSplit_sound`):**
   closed-form rational solution `(τ_X, Δτ, τ_split, α_GUT⁻¹)` to
   `α_i⁻¹(M_Z) = α_GUT⁻¹ + b_SM,i · τ_X + Δb_i · Δτ` (`i = 1, 2, 3`), proving exact 1-loop
   uniqueness and `nGen`-independence of `(τ_X, Δτ, τ_split)`.
2. **Generic Multi-Scale LP Duality (`validHierarchy_lp_dual_bounds`) & `SU(5)` Sector Theorems:**
   - Minimal Georgi–Glashow `[5_H, 24_H]`: impossible for EVERY arbitrary multi-scale mass
     hierarchy `M_k ∈ [M_k^{min}, M_X]` across the entire PDG 2024 box (LP duality `(7/10, -1)`).
   - `[24_H, 45_H]` & `[5_H, 24_H, 45_H]`: impossible at PDG 2024 central couplings for EVERY
     multi-scale mass hierarchy respecting the proton-decay scalar floor
     `M_T, M_{(3,3,-1/3)} ≥ 10^{12} GeV` (two-case LP duality `(6/5, -1)` and `(7/10, -1)`),
     paired with an explicit counterfactual witness when the `10^{12} GeV` floor on `(3, 3, -1/3)`
     is lifted.
   - `[5_H, 15_H, 24_H]`: universal upper bound `τ_X ≤ 4.62` (`M_X < 4 × 10^{14} GeV`) across
     ALL arbitrary mass hierarchies and the ENTIRE PDG 2024 box (fixed-mixing Super-K exclusion),
     paired with an explicit witness placing EVERY BSM scalar (all colored AND doubly-charged
     scalars, including `D3(1, 3, 1)` and `Sig3(1, 3, 0)_R`) at `M_k ≥ 1 TeV`
     (`τ_X = 7273/1600 ≈ 4.546`, `M_X ≈ 2.31 × 10^{14} GeV`), satisfying BOTH
     `SatisfiesFreeMixingSK2004` and `SatisfiesFreeMixingSK2020`.
   - `[15_H, 24_H, 45_H]` & `[5_H, 15_H, 24_H, 45_H]`: explicit witnesses respecting the 3-tier
     mass floor (formal `M_Z` lower bound for uncolored singly- or neutrally-charged EW scalars /
     `1 TeV` LHC floor for colored AND doubly-charged scalars / `10^{12} GeV` for proton-decay
     mediators; all BSM scalars `≥ 1 TeV` in `[15_H, 24_H, 45_H]`, and zero light proton-decay
     mediators in `[5_H, 15_H, 24_H, 45_H]`), surviving Super-K under BOTH fixed and free mixing.
-/

namespace EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Exact 2×2 Threshold / Two-Scale Unification Linear Solver -/

/-- Pure-data exact rational solution to the 1-loop 2×2 threshold-unification linear system
(zero `Prop` fields). -/
structure ThresholdSolution where
  det : ℚ
  tauX : ℚ
  deltaTau : ℚ
  tauSplit : ℚ
  alphaGUTInv : ℚ
  deriving DecidableEq, Repr

/-- Exact rational conversion from `Δτ = ln(M_X / M_split) / (2π)` to decades
`log₁₀(M_X / M_split) = (2π / ln 10) · Δτ ≈ 2.72875 · Δτ`. -/
def decadesOfTau (dt : ℚ) : ℚ := dt * (272875 / 100000)

/-- Closed-form Cramer solution to `α_i⁻¹(M_Z) = α_GUT⁻¹ + b_SM,i · τ_X + Δb_i · Δτ` (`i = 1, 2, 3`). -/
def solveThresholdSplit (a1Inv a2Inv a3Inv : ℚ) (nGen : ℕ) (db : ℚ × ℚ × ℚ) : ThresholdSolution :=
  let b1 := smBeta1OfGen nGen 0
  let b2 := smBeta1OfGen nGen 1
  let b3 := smBeta1OfGen nGen 2
  let a12 := a1Inv - a2Inv
  let a23 := a2Inv - a3Inv
  let b12 := b1 - b2
  let b23 := b2 - b3
  let db12 := db.1 - db.2.1
  let db23 := db.2.1 - db.2.2
  let det := b12 * db23 - b23 * db12
  let tauX := (a12 * db23 - a23 * db12) / det
  let deltaTau := (b12 * a23 - b23 * a12) / det
  let tauSplit := tauX - deltaTau
  let alphaGUTInv := a1Inv - b1 * tauX - db.1 * deltaTau
  ⟨det, tauX, deltaTau, tauSplit, alphaGUTInv⟩

/-- **Exact Algebraic Soundness of `solveThresholdSplit`:**
Whenever `det ≠ 0`, `solveThresholdSplit` satisfies all three 1-loop threshold unification
equations identically, and `(det, τ_X, Δτ, τ_split)` are strictly independent of `nGen`. -/
theorem solveThresholdSplit_sound (a1Inv a2Inv a3Inv : ℚ) (nGen : ℕ) (db : ℚ × ℚ × ℚ)
    (hdet : (solveThresholdSplit a1Inv a2Inv a3Inv nGen db).det ≠ 0) :
    let s := solveThresholdSplit a1Inv a2Inv a3Inv nGen db
    (s.alphaGUTInv + smBeta1OfGen nGen 0 * s.tauX + db.1 * s.deltaTau = a1Inv ∧
     s.alphaGUTInv + smBeta1OfGen nGen 1 * s.tauX + db.2.1 * s.deltaTau = a2Inv ∧
     s.alphaGUTInv + smBeta1OfGen nGen 2 * s.tauX + db.2.2 * s.deltaTau = a3Inv) ∧
    (s.det = (solveThresholdSplit a1Inv a2Inv a3Inv 3 db).det ∧
     s.tauX = (solveThresholdSplit a1Inv a2Inv a3Inv 3 db).tauX ∧
     s.deltaTau = (solveThresholdSplit a1Inv a2Inv a3Inv 3 db).deltaTau ∧
     s.tauSplit = (solveThresholdSplit a1Inv a2Inv a3Inv 3 db).tauSplit) := by
  have hd := smBeta1OfGen_diffs_independent_of_nGen nGen
  have hd3 := smBeta1OfGen_diffs_independent_of_nGen 3
  have h12 : smBeta1OfGen nGen 0 - smBeta1OfGen nGen 1 = 109 / 15 := hd.2.1
  have h23 : smBeta1OfGen nGen 1 - smBeta1OfGen nGen 2 = 23 / 6 := hd.2.2.1
  have h12_3 : smBeta1OfGen 3 0 - smBeta1OfGen 3 1 = 109 / 15 := hd3.2.1
  have h23_3 : smBeta1OfGen 3 1 - smBeta1OfGen 3 2 = 23 / 6 := hd3.2.2.1
  set D : ℚ := (109 / 15 : ℚ) * (db.2.1 - db.2.2) - (23 / 6 : ℚ) * (db.1 - db.2.1)
  have hD : D ≠ 0 := by simpa only [solveThresholdSplit, h12, h23, D] using hdet
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [solveThresholdSplit]; ring
  · have hb1 : smBeta1OfGen nGen 1 = smBeta1OfGen nGen 0 - 109 / 15 := by linarith
    simp only [solveThresholdSplit]; rw [h12, h23, hb1]
    change a1Inv - smBeta1OfGen nGen 0 * (((a1Inv - a2Inv) * (db.2.1 - db.2.2) -
        (a2Inv - a3Inv) * (db.1 - db.2.1)) / D) -
      db.1 * (((109 / 15 : ℚ) * (a2Inv - a3Inv) - (23 / 6 : ℚ) * (a1Inv - a2Inv)) / D) +
      (smBeta1OfGen nGen 0 - 109 / 15) * (((a1Inv - a2Inv) * (db.2.1 - db.2.2) -
        (a2Inv - a3Inv) * (db.1 - db.2.1)) / D) +
      db.2.1 * (((109 / 15 : ℚ) * (a2Inv - a3Inv) - (23 / 6 : ℚ) * (a1Inv - a2Inv)) / D) = a2Inv
    field_simp [hD]; simp only [D]; ring
  · have hb2 : smBeta1OfGen nGen 2 = smBeta1OfGen nGen 0 - 109 / 15 - 23 / 6 := by linarith
    simp only [solveThresholdSplit]; rw [h12, h23, hb2]
    change a1Inv - smBeta1OfGen nGen 0 * (((a1Inv - a2Inv) * (db.2.1 - db.2.2) -
        (a2Inv - a3Inv) * (db.1 - db.2.1)) / D) -
      db.1 * (((109 / 15 : ℚ) * (a2Inv - a3Inv) - (23 / 6 : ℚ) * (a1Inv - a2Inv)) / D) +
      (smBeta1OfGen nGen 0 - 109 / 15 - 23 / 6) * (((a1Inv - a2Inv) * (db.2.1 - db.2.2) -
        (a2Inv - a3Inv) * (db.1 - db.2.1)) / D) +
      db.2.2 * (((109 / 15 : ℚ) * (a2Inv - a3Inv) - (23 / 6 : ℚ) * (a1Inv - a2Inv)) / D) = a3Inv
    field_simp [hD]; simp only [D]; ring
  · simp only [solveThresholdSplit, h12, h23, h12_3, h23_3]
  · simp only [solveThresholdSplit, h12, h23, h12_3, h23_3]
  · simp only [solveThresholdSplit, h12, h23, h12_3, h23_3]
  · simp only [solveThresholdSplit, h12, h23, h12_3, h23_3]

/-! ## 2. Generic Multi-Scale LP Duality & Universal `SU(5)` Sector Theorems -/

/-- Exact 1-loop multi-scale threshold unification predicate for a list `fs` of splittable scalar
fragments at arbitrary independent scales `M_k ∈ [M_k^{min}, M_X]` (`dtau k = ln(M_X / M_k) / (2π)`),
either enforcing (`enforcePdecFloor = true`) or relaxing (`enforcePdecFloor = false`) the 3-tier
floor (`10^{12} GeV` proton-decay mediators / `1 TeV` colored & doubly-charged scalars / formal
`M_Z` lower bound for uncolored singly- or neutrally-charged EW scalars). -/
def IsValidFragmentHierarchy (fs : List SMFragmentSpec) (enforcePdecFloor : Bool)
    (a1Inv a2Inv a3Inv : ℚ) (nGen : ℕ) (aGInv tauX : ℚ) (dtau : Fin fs.length → ℚ) : Prop :=
  0 < tauX ∧ 0 < aGInv ∧
  (∀ k : Fin fs.length,
    0 ≤ dtau k ∧ dtau k ≤ max 0 (tauX - if enforcePdecFloor then (fs[k]).tauMin else 0)) ∧
  aGInv + smBeta1OfGen nGen 0 * tauX +
    ∑ k : Fin fs.length, (fs[k]).deltaBeta1.1 * dtau k = a1Inv ∧
  aGInv + smBeta1OfGen nGen 1 * tauX +
    ∑ k : Fin fs.length, (fs[k]).deltaBeta1.2.1 * dtau k = a2Inv ∧
  aGInv + smBeta1OfGen nGen 2 * tauX +
    ∑ k : Fin fs.length, (fs[k]).deltaBeta1.2.2 * dtau k = a3Inv

/-- Computable dual weight `w(f) = l₁ Δb₁₂(f) + l₂ Δb₂₃(f)` for LP duality certificates. -/
def dualWeight (l1 l2 : ℚ) (f : SMFragmentSpec) : ℚ :=
  l1 * f.deltaBetaDiffs.1 + l2 * f.deltaBetaDiffs.2

/-- **Generic Multi-Scale LP Duality Lemma:**
For ANY fragment list `fs`, ANY dual multipliers `(l₁, l₂)`, and ANY valid multi-scale hierarchy
`h : IsValidFragmentHierarchy fs ef a1 a2 a3 nGen aG tauX dtau`, produces exact algebraic upper
bounds on `τ_X` in three regimes: unconditional (`tMin ≥ 0`), high-scale (`τ_X ≥ 92/25`), and
sub-floor (`ef = true`, `τ_X ≤ 92/25`). -/
theorem validHierarchy_lp_dual_bounds {fs : List SMFragmentSpec} {ef : Bool}
    {a1 a2 a3 : ℚ} {nGen : ℕ} {aG tauX : ℚ} {dtau : Fin fs.length → ℚ}
    (h : IsValidFragmentHierarchy fs ef a1 a2 a3 nGen aG tauX dtau) (l1 l2 : ℚ) :
    let w := fun k : Fin fs.length => dualWeight l1 l2 (fs[k])
    let tMin := fun k : Fin fs.length => if ef then (fs[k]).tauMin else 0
    (l1 * (109 / 15) + l2 * (23 / 6) +
        ∑ k : Fin fs.length, if w k < 0 then w k else 0) * tauX ≤
      l1 * (a1 - a2) + l2 * (a2 - a3) ∧
    (92 / 25 ≤ tauX →
      (l1 * (109 / 15) + l2 * (23 / 6) +
          ∑ k : Fin fs.length, if w k < 0 then w k else 0) * tauX ≤
        l1 * (a1 - a2) + l2 * (a2 - a3) +
          ∑ k : Fin fs.length, if w k < 0 then w k * tMin k else 0) ∧
    (ef = true → tauX ≤ 92 / 25 →
      (l1 * (109 / 15) + l2 * (23 / 6) +
          ∑ k : Fin fs.length, if w k < 0 ∧ !(fs[k]).mediatesProtonDecay then w k else 0) * tauX ≤
        l1 * (a1 - a2) + l2 * (a2 - a3)) := by
  rcases h with ⟨htau, _, hbd, h1, h2, h3⟩
  have hd := smBeta1OfGen_diffs_independent_of_nGen nGen
  have h12 : smBeta1OfGen nGen 0 - smBeta1OfGen nGen 1 = 109 / 15 := hd.2.1
  have h23 : smBeta1OfGen nGen 1 - smBeta1OfGen nGen 2 = 23 / 6 := hd.2.2.1
  have hE1 : (109 / 15 : ℚ) * tauX + ∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.1 * dtau k = a1 - a2 := by
    have hsum : ∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.1 * dtau k =
        (∑ k : Fin fs.length, (fs[k]).deltaBeta1.1 * dtau k) -
        (∑ k : Fin fs.length, (fs[k]).deltaBeta1.2.1 * dtau k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        change ((fs[k]).deltaBeta1.1 - (fs[k]).deltaBeta1.2.1) * dtau k = _; ring
    rw [hsum]; linear_combination h1 - h2 - tauX * h12
  have hE2 : (23 / 6 : ℚ) * tauX + ∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.2 * dtau k = a2 - a3 := by
    have hsum : ∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.2 * dtau k =
        (∑ k : Fin fs.length, (fs[k]).deltaBeta1.2.1 * dtau k) -
        (∑ k : Fin fs.length, (fs[k]).deltaBeta1.2.2 * dtau k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        change ((fs[k]).deltaBeta1.2.1 - (fs[k]).deltaBeta1.2.2) * dtau k = _; ring
    rw [hsum]; linear_combination h2 - h3 - tauX * h23
  have hComb : (l1 * (109 / 15) + l2 * (23 / 6)) * tauX +
      ∑ k : Fin fs.length, dualWeight l1 l2 (fs[k]) * dtau k =
      l1 * (a1 - a2) + l2 * (a2 - a3) := by
    have hsum : ∑ k : Fin fs.length, dualWeight l1 l2 (fs[k]) * dtau k =
        l1 * (∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.1 * dtau k) +
        l2 * (∑ k : Fin fs.length, (fs[k]).deltaBetaDiffs.2 * dtau k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by unfold dualWeight; ring
    rw [hsum]; linear_combination l1 * hE1 + l2 * hE2
  have htMin_nn : ∀ k : Fin fs.length, 0 ≤ (if ef then (fs[k]).tauMin else 0) := fun k => by
    by_cases h1 : ef = true
    · simp only [h1, ↓reduceIte, SMFragmentSpec.tauMin, scalarProtonMediatorTauMin, coloredColliderTauMin]
      split_ifs <;> norm_num
    · simp only [h1]; norm_num
  have htMin_le : ∀ k : Fin fs.length, (if ef then (fs[k]).tauMin else 0) ≤ 92 / 25 := fun k => by
    by_cases h1 : ef = true
    · simp only [h1, ↓reduceIte, SMFragmentSpec.tauMin, scalarProtonMediatorTauMin, coloredColliderTauMin]
      split_ifs <;> norm_num
    · simp only [h1]; norm_num
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hsum_le : (∑ k : Fin fs.length, if dualWeight l1 l2 (fs[k]) < 0 then dualWeight l1 l2 (fs[k]) else 0) * tauX ≤
        ∑ k : Fin fs.length, dualWeight l1 l2 (fs[k]) * dtau k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hbk := hbd k
      have hle_tau : dtau k ≤ tauX := le_trans hbk.2 (max_le htau.le (by linarith [htMin_nn k]))
      by_cases hw : dualWeight l1 l2 (fs[k]) < 0
      · simp only [hw, ↓reduceIte]; exact mul_le_mul_of_nonpos_left hle_tau hw.le
      · simp only [hw, ↓reduceIte, zero_mul]; exact mul_nonneg (not_lt.mp hw) hbk.1
    linarith
  · intro hge
    have hsum_le :
        (∑ k : Fin fs.length, if dualWeight l1 l2 (fs[k]) < 0 then dualWeight l1 l2 (fs[k]) else 0) * tauX -
        (∑ k : Fin fs.length, if dualWeight l1 l2 (fs[k]) < 0
          then dualWeight l1 l2 (fs[k]) * (if ef then (fs[k]).tauMin else 0) else 0) ≤
        ∑ k : Fin fs.length, dualWeight l1 l2 (fs[k]) * dtau k := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hbk := hbd k
      have hsub_nn : 0 ≤ tauX - (if ef then (fs[k]).tauMin else 0) := by linarith [htMin_le k]
      have hle : dtau k ≤ tauX - (if ef then (fs[k]).tauMin else 0) := by
        have h2 := hbk.2; rw [max_eq_right hsub_nn] at h2; exact h2
      by_cases hw : dualWeight l1 l2 (fs[k]) < 0
      · simp only [hw, ↓reduceIte]; nlinarith
      · simp only [hw, ↓reduceIte, zero_mul, sub_self]; exact mul_nonneg (not_lt.mp hw) hbk.1
    linarith
  · intro hef hle92
    subst hef
    have hsum_le :
        (∑ k : Fin fs.length, if dualWeight l1 l2 (fs[k]) < 0 ∧ !(fs[k]).mediatesProtonDecay
          then dualWeight l1 l2 (fs[k]) else 0) * tauX ≤
        ∑ k : Fin fs.length, dualWeight l1 l2 (fs[k]) * dtau k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hbk := hbd k
      by_cases hw : dualWeight l1 l2 (fs[k]) < 0
      · by_cases hp : (fs[k]).mediatesProtonDecay = true
        · have hdt0 : dtau k = 0 := by
            have htm : (fs[k]).tauMin = 92 / 25 := by
              unfold SMFragmentSpec.tauMin scalarProtonMediatorTauMin; rw [hp]; rfl
            have h2 := hbk.2
            simp only [↓reduceIte, htm] at h2
            rw [max_eq_left (show tauX - 92 / 25 ≤ 0 by linarith)] at h2
            linarith [hbk.1]
          rw [hdt0, mul_zero]; split_ifs <;> nlinarith
        · have hle_tau : dtau k ≤ tauX := le_trans hbk.2 (max_le htau.le (by linarith [htMin_nn k]))
          simp only [hw, hp, Bool.not_false, and_self, ↓reduceIte]
          exact mul_le_mul_of_nonpos_left hle_tau hw.le
      · simp only [hw, false_and, ↓reduceIte, zero_mul]
        exact mul_nonneg (not_lt.mp hw) hbk.1
    linarith

/-- **Universal Multi-Scale Impossibility for Minimal Georgi–Glashow `SU(5)` (`[5_H, 24_H]`):**
Across the ENTIRE PDG 2024 uncertainty box and EVERY `nGen : ℕ`, NO arbitrary multi-scale mass
hierarchy `M_k ∈ [M_Z, M_X]` of `[5_H, 24_H]` (even relaxing the color-triplet floor!) can unify
the three SM gauge couplings at one loop. -/
theorem su5_minimal_5_24_impossible_all_hierarchies (enforcePdec : Bool) (nGen : ℕ)
    {a3Inv a2Inv a1Inv : ℚ} (hBox : InPDG2024GaugeBox a3Inv a2Inv a1Inv)
    (aGInv tauX : ℚ) (dtau : Fin (su5SplittableFragments true false true false).length → ℚ) :
    ¬ IsValidFragmentHierarchy (su5SplittableFragments true false true false) enforcePdec
        a1Inv a2Inv a3Inv nGen aGInv tauX dtau := by
  intro h
  rcases hBox with ⟨⟨_, ha3H⟩, ⟨ha2L, ha2H⟩, ⟨_, ha1H⟩⟩
  have hlp := (validHierarchy_lp_dual_bounds h (7 / 10) (-1)).1
  have hsum : (∑ k : Fin (su5SplittableFragments true false true false).length,
      if dualWeight (7 / 10) (-1) ((su5SplittableFragments true false true false)[k]) < 0
      then dualWeight (7 / 10) (-1) ((su5SplittableFragments true false true false)[k]) else 0) =
      -(17 / 30) := by decide +kernel
  rw [hsum] at hlp
  have htau : 0 < tauX := h.1
  linarith

/-- **Multi-Scale Impossibility for `SU(5)` `[5_H, 24_H, 45_H]` and `[24_H, 45_H]`
Under the Scalar Proton-Decay Floor `M_T, M_{(3,3,-1/3)} ≥ 10^{12} GeV`:**
1. At PDG 2024 central couplings and EVERY `nGen : ℕ`, NO multi-scale mass hierarchy of
   `[5_H, 24_H, 45_H]` or `[24_H, 45_H]` can unify while keeping proton-decay mediators
   `(3, 1, -1/3)` and `(3, 3, -1/3)` above `10^{12} GeV` (`tauMin = 92/25`).
2. Non-vacuity counterfactual: lifting the `10^{12} GeV` floor on `(3, 3, -1/3)` in `[24_H, 45_H]`
   DOES yield an exact 1-loop unification witness (`τ_X = 82161/15800`, `τ_{F33} ≈ 2.10`). -/
theorem su5_45_without_15_impossible_with_pdec_floor :
    (∀ (nGen : ℕ) (aGInv tauX : ℚ)
        (dtau : Fin (su5SplittableFragments true false true true).length → ℚ),
      ¬ IsValidFragmentHierarchy (su5SplittableFragments true false true true) true
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          nGen aGInv tauX dtau) ∧
    (∀ (nGen : ℕ) (aGInv tauX : ℚ)
        (dtau : Fin (su5SplittableFragments false false true true).length → ℚ),
      ¬ IsValidFragmentHierarchy (su5SplittableFragments false false true true) true
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          nGen aGInv tauX dtau) ∧
    (∃ dtau : Fin (su5SplittableFragments false false true true).length → ℚ,
      IsValidFragmentHierarchy (su5SplittableFragments false false true true) false
        (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
        3 (1040249 / 31600) (82161 / 15800) dtau) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nGen aGInv tauX dtau h
    by_cases hge : (92 / 25 : ℚ) ≤ tauX
    · have hlp := (validHierarchy_lp_dual_bounds h (6 / 5) (-1)).2.1 hge
      have hs1 : (∑ k : Fin (su5SplittableFragments true false true true).length,
          if dualWeight (6 / 5) (-1) ((su5SplittableFragments true false true true)[k]) < 0
          then dualWeight (6 / 5) (-1) ((su5SplittableFragments true false true true)[k]) else 0) =
          -(696 / 150) := by decide +kernel
      have hs2 : (∑ k : Fin (su5SplittableFragments true false true true).length,
          if dualWeight (6 / 5) (-1) ((su5SplittableFragments true false true true)[k]) < 0
          then dualWeight (6 / 5) (-1) ((su5SplittableFragments true false true true)[k]) *
            (su5SplittableFragments true false true true)[k].tauMin else 0) =
          -(16836 / 1250) := by decide +kernel
      simp only [↓reduceIte, hs1, hs2, pdg2024AlphaInvCentral, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hlp
      linarith
    · have hlp := (validHierarchy_lp_dual_bounds h (7 / 10) (-1)).2.2 rfl (le_of_not_ge hge)
      have hs : (∑ k : Fin (su5SplittableFragments true false true true).length,
          if dualWeight (7 / 10) (-1) ((su5SplittableFragments true false true true)[k]) < 0 ∧
            !((su5SplittableFragments true false true true)[k]).mediatesProtonDecay
          then dualWeight (7 / 10) (-1) ((su5SplittableFragments true false true true)[k]) else 0) =
          -(39 / 50) := by decide +kernel
      simp only [hs, pdg2024AlphaInvCentral, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hlp
      have htau : 0 < tauX := h.1
      linarith
  · intro nGen aGInv tauX dtau h
    by_cases hge : (92 / 25 : ℚ) ≤ tauX
    · have hlp := (validHierarchy_lp_dual_bounds h (6 / 5) (-1)).2.1 hge
      have hs1 : (∑ k : Fin (su5SplittableFragments false false true true).length,
          if dualWeight (6 / 5) (-1) ((su5SplittableFragments false false true true)[k]) < 0
          then dualWeight (6 / 5) (-1) ((su5SplittableFragments false false true true)[k]) else 0) =
          -(659 / 150) := by decide +kernel
      have hs2 : (∑ k : Fin (su5SplittableFragments false false true true).length,
          if dualWeight (6 / 5) (-1) ((su5SplittableFragments false false true true)[k]) < 0
          then dualWeight (6 / 5) (-1) ((su5SplittableFragments false false true true)[k]) *
            (su5SplittableFragments false false true true)[k].tauMin else 0) =
          -(16836 / 1250) := by decide +kernel
      simp only [↓reduceIte, hs1, hs2, pdg2024AlphaInvCentral, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hlp
      linarith
    · have hlp := (validHierarchy_lp_dual_bounds h (7 / 10) (-1)).2.2 rfl (le_of_not_ge hge)
      have hs : (∑ k : Fin (su5SplittableFragments false false true true).length,
          if dualWeight (7 / 10) (-1) ((su5SplittableFragments false false true true)[k]) < 0 ∧
            !((su5SplittableFragments false false true true)[k]).mediatesProtonDecay
          then dualWeight (7 / 10) (-1) ((su5SplittableFragments false false true true)[k]) else 0) =
          -(17 / 30) := by decide +kernel
      simp only [hs, pdg2024AlphaInvCentral, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hlp
      have htau : 0 < tauX := h.1
      linarith
  · refine ⟨![0, 0, 0, 82161 / 15800, 0, 49013 / 15800, 0, 0, 0], ?_⟩
    exact ⟨by norm_num, by norm_num, fun k => by fin_cases k <;> decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Universal Fixed-Mixing Exclusion & Free-Mixing Survival for `SU(5)` `[5_H, 15_H, 24_H]`:**
1. Across the ENTIRE PDG 2024 box and EVERY `nGen : ℕ`, EVERY arbitrary multi-scale mass hierarchy
   `M_k ∈ [M_k^{min}, M_X]` of `[5_H, 15_H, 24_H]` satisfies `τ_X ≤ 462/100` (`M_X < 4 × 10^{14} GeV`);
   for any `α_GUT⁻¹ ≤ 60` (covering both `nGen = 3` and `nGen = 1`), it is **excluded** by Super-K
   2020 under fixed fermion mixing (`protonLifetimeYr < 2.4 × 10^{34} yr`).
2. Explicit feasible witness placing **every** BSM scalar (all colored scalars `S32, Σ₈`, the
   doubly-charged triplet `D3(1, 3, 1)`, AND the uncolored triplet `Σ₃(1, 3, 0)_R`, with `T, S6, Σ₁`
   at `M_X`) strictly above `1 TeV` (`∀ k, dtau k ≤ τ_X − 39/100`): achieves
   `τ_X = 7273/1600 ≈ 4.546` (`M_X ≈ 2.31 × 10^{14} GeV`, `α_GUT⁻¹ = 36241/960 ≈ 37.75`),
   satisfying BOTH `SatisfiesFreeMixingSK2004` (`4.3 × 10^{14} √α_GUT GeV`, `arXiv:hep-ph/0410198`
   eq. (10)) AND `SatisfiesFreeMixingSK2020` (rescaled to Super-K 2020), while failing fixed mixing. -/
theorem su5_5_15_24_excluded_fixed_survives_free :
    (∀ (enforcePdec : Bool) (nGen : ℕ) {a3Inv a2Inv a1Inv : ℚ},
      InPDG2024GaugeBox a3Inv a2Inv a1Inv →
      ∀ (aGInv tauX : ℚ) (dtau : Fin (su5SplittableFragments true true true false).length → ℚ),
        IsValidFragmentHierarchy (su5SplittableFragments true true true false) enforcePdec
          a1Inv a2Inv a3Inv nGen aGInv tauX dtau →
        tauX ≤ 462 / 100 ∧
        (aGInv ≤ 60 →
          ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (tauX : ℝ)) (1 / (aGInv : ℝ))))) ∧
    (∃ dtau : Fin (su5SplittableFragments true true true false).length → ℚ,
      IsValidFragmentHierarchy (su5SplittableFragments true true true false) true
        (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
        3 (36241 / 960) (7273 / 1600) dtau ∧
      (∀ k, dtau k ≤ 7273 / 1600 - coloredColliderTauMin) ∧
      SatisfiesFreeMixingSK2004 (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ)) ∧
      SatisfiesFreeMixingSK2020 (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ)) ∧
      ¬ superKProtonLimit.satisfiedBy
        (protonLifetimeYr (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro enforcePdec nGen a3Inv a2Inv a1Inv hBox aGInv tauX dtau h
    rcases hBox with ⟨⟨_, _⟩, ⟨ha2L, _⟩, ⟨_, ha1H⟩⟩
    have hlp := (validHierarchy_lp_dual_bounds h 1 0).1
    have hs : (∑ k : Fin (su5SplittableFragments true true true false).length,
        if dualWeight 1 0 ((su5SplittableFragments true true true false)[k]) < 0
        then dualWeight 1 0 ((su5SplittableFragments true true true false)[k]) else 0) =
        -(13 / 15) := by decide +kernel
    rw [hs] at hlp
    have htau_le : tauX ≤ 462 / 100 := by linarith
    refine ⟨htau_le, fun ha60 => ?_⟩
    have htauR : (tauX : ℝ) ≤ 462 / 100 := by
      have := (Rat.cast_le (K := ℝ)).mpr htau_le; push_cast at this; exact this
    have ha0R : (0 : ℝ) < (aGInv : ℝ) := by exact_mod_cast h.2.1
    have haR : (aGInv : ℝ) ≤ 60 := by exact_mod_cast ha60
    exact (tauX_le_462_100_fails_fixedMixing htauR ha0R haR).2
  · have hfree := tauX_ge_454_100_survives_freeMixing (τX := ((7273 / 1600 : ℚ) : ℝ))
      (αInv := ((36241 / 960 : ℚ) : ℝ)) (by norm_num) (by norm_num)
    refine ⟨![0, 0, 6649 / 1600, 6649 / 1600, 369 / 160, 6649 / 1600, 0], ?_,
      fun k => by fin_cases k <;> decide +kernel, hfree.1, hfree.2, ?_⟩
    · exact ⟨by norm_num, by norm_num, fun k => by fin_cases k <;> decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact (tauX_le_462_100_fails_fixedMixing (by norm_num) (by norm_num) (by norm_num)).2

/-- **`SU(5)` `[15_H, 24_H, 45_H]` & `[5_H, 15_H, 24_H, 45_H]` Survive Super-K Under BOTH Fixed
and Free Fermion Mixing (Respecting the 1 TeV Colored & Doubly-Charged Collider Floor and the
`10^{12} GeV` Proton-Decay Floor):**
1. `[15_H, 24_H, 45_H]` places **every** BSM scalar strictly above `1 TeV` (`S32, Σ₈, Σ₃, F82` at
   `1 TeV`, doubly-charged `D3` at `τ = 1737/460`, `F33` at `10^{12} GeV`, all others at `M_X`),
   unifying at `τ_X = 6231/1150 > 5.05` (`M_X ≈ 5.56 × 10^{16} GeV`, `α_GUT⁻¹ = 143897/4600 > 31`).
2. `[5_H, 15_H, 24_H, 45_H]` keeps ALL proton-decay mediators (`T, F33, F31`) strictly at `M_X`
   and all colored AND doubly-charged scalars (`S32, D3, F82, Σ₈`) at `M ≥ 1 TeV`, placing only
   the uncolored singly- or neutrally-charged EW scalars `Σ₃(1, 3, 0)_R` and `F12(1, 2, 1/2)_C` at
   the formal lower bound `M_Z`, unifying at `τ_X = 14507/2900 ≈ 5.002` (`M_X ≈ 4.08 × 10^{15} GeV`,
   `α_GUT⁻¹ = 273169/8700 > 31`). (Allowing `F33` at `10^{12} GeV` as in `[15_H, 24_H, 45_H]`
   alternatively raises every BSM scalar above `1 TeV`.)
Both satisfy `superKProtonLimit` under fixed mixing AND `SatisfiesFreeMixingSK2004` / `SK2020`. -/
theorem su5_15_45_survives_both_mixings :
    (∃ dtau : Fin (su5SplittableFragments false true true true).length → ℚ,
      IsValidFragmentHierarchy (su5SplittableFragments false true true true) true
        (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
        3 (143897 / 4600) (6231 / 1150) dtau ∧
      (∀ k, dtau k ≤ 6231 / 1150 - coloredColliderTauMin) ∧
      superKProtonLimit.satisfiedBy
        (protonLifetimeYr (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ))) ∧
      SatisfiesFreeMixingSK2004 (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ)) ∧
      SatisfiesFreeMixingSK2020 (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ))) ∧
    (∃ dtau : Fin (su5SplittableFragments true true true true).length → ℚ,
      IsValidFragmentHierarchy (su5SplittableFragments true true true true) true
        (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
        3 (273169 / 8700) (14507 / 2900) dtau ∧
      superKProtonLimit.satisfiedBy
        (protonLifetimeYr (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ))) ∧
      SatisfiesFreeMixingSK2004 (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ)) ∧
      SatisfiesFreeMixingSK2020 (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ))) := by
  constructor
  · have hsurv := tauX_ge_505_100_survives_fixedMixing
      (τX := ((6231 / 1150 : ℚ) : ℝ)) (αInv := ((143897 / 4600 : ℚ) : ℝ))
      (by norm_num) (by norm_num)
    refine ⟨![0, 2313 / 460, 3777 / 2300, 2313 / 460, 2313 / 460, 0,
        2313 / 460, 0, 1999 / 1150, 0, 0, 0],
      ⟨by norm_num, by norm_num, fun k => by fin_cases k <;> decide +kernel,
       by decide +kernel, by decide +kernel, by decide +kernel⟩,
      fun k => by fin_cases k <;> decide +kernel, hsurv.1, hsurv.2.1, hsurv.2.2⟩
  · refine ⟨![0, 0, 3344 / 725, 3344 / 725, 769 / 290, 14507 / 2900, 0,
        3344 / 725, 0, 0, 0, 0, 0, 14507 / 2900],
      ⟨by norm_num, by norm_num, fun k => by fin_cases k <;> decide +kernel,
       by decide +kernel, by decide +kernel, by decide +kernel⟩,
      tauX_ge_14507_2900_survives_fixedMixing (by norm_num) (by norm_num)⟩

end EverythingIsALie.Translators.GUTThresholdUnification
