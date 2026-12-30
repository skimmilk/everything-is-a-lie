/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterDom
import SymmetryPhysics.LatticeGauge.LatticeQCD.FixedCouplingStringBreaking

/-!
# Super-Polymer Kotecký–Preiss Convergence & Fixed-Coupling Window (`N ≥ 3`, All `N_f ≥ 1`)

Establishes volume-uniform and loop-size-uniform Kotecký–Preiss convergence for both the
super-polymer numerator gas `(SuperBox rp, superIncompat rp, zSuper)` and the bulk denominator gas
`(BulkBox L, bulkIncompatR, zBulk)` in 4D `SU(N)` (`N ≥ 3`) dynamical Wilson-fermion Lattice QCD
with `N_f ≥ 1` flavors in the deep strong-coupling regime (far from any continuum scaling limit):

1. **Explicit `(N, N_f)` Fixed-Coupling Window (`InBareWilsonPerimWindow`):**
   `0 < β ∧ 0 < κ ∧ 2^164 * Nf^3 * N^5 * κ ≤ 1 ∧ 2^168 * Nf^4 * N^4 * (exp (2β) - 1) ≤ κ^4`,
   strictly independent of finite-volume box size `L` and rectangle dimensions `R, T`.
2. **Window Inclusions & Non-Vacuity (`exists_inBareWilsonPerimWindow`,
   `inCoupledQCDWindow_of_inBareWilsonPerimWindow`,
   `inStrongCouplingWindow_of_inBareWilsonPerimWindow`):**
   Proves `InBareWilsonPerimWindow N Nf` is non-empty for all `N ≥ 3, N_f ≥ 1` and lies strictly
   inside BOTH `InCoupledQCDWindow N Nf` (giving exhaustion-independent infinite-volume bulk
   expectations) AND `InStrongCouplingWindow` (giving the pure-gauge `SU(N)` area-law upper bound
   at the exact same fixed `(β, κ)`).
3. **Kotecký–Preiss Convergence & Touching-Cluster Bounds
   (`koteckyPreissCond_bareWilson_and_touch_bounds`):**
   Proves Kotecký–Preiss convergence for both numerator and denominator polymer gases and linear
   perimeter bounds `≤ (1 / 4) * (2 * (R + T))` on both touching-cluster sums.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Explicit Fixed-Coupling Window & Inclusion in Bulk/Area-Law Windows -/

section FixedCouplingWindow

/-- Explicit `(N, N_f)` fixed-coupling window for the 4D `SU(N)` (`N ≥ 3`) dynamical-quark bare
Wilson-loop perimeter-law lower bound and string breaking (deep strong-coupling regime, strictly
independent of finite-volume box size `L` and rectangle dimensions `R, T`). -/
def InBareWilsonPerimWindow (N Nf : ℕ) (β κ : ℝ) : Prop :=
  0 < β ∧ 0 < κ ∧
  (2 : ℝ) ^ 164 * (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 * κ ≤ 1 ∧
  (2 : ℝ) ^ 168 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 * (Real.exp (2 * β) - 1) ≤ κ ^ 4

/-- Non-emptiness of `InBareWilsonPerimWindow N Nf` for ALL `N ≥ 3` and ALL `N_f ≥ 1`. -/
theorem exists_inBareWilsonPerimWindow {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf) :
    ∃ β κ : ℝ, InBareWilsonPerimWindow N Nf β κ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNfpos : (0 : ℝ) < (Nf : ℝ) := Nat.cast_pos.mpr (by omega)
  set Dκ : ℝ := (2 : ℝ) ^ 164 * (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5
  set κ : ℝ := 1 / Dκ
  have hDκ : 0 < Dκ := by positivity
  have hκ : 0 < κ := by positivity
  set Dβ : ℝ := (2 : ℝ) ^ 168 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4
  have hDβ : 0 < Dβ := by positivity
  set x : ℝ := κ ^ 4 / Dβ
  have hx : 0 < x := by positivity
  set β : ℝ := (1 / 2) * Real.log (1 + x)
  have hβ : 0 < β := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hexp : Real.exp (2 * β) - 1 = x := by
    rw [show 2 * β = Real.log (1 + x) by simp only [β]; ring, Real.exp_log (by linarith)]; ring
  refine ⟨β, κ, hβ, hκ, ?_, ?_⟩
  · change Dκ * (1 / Dκ) ≤ 1; rw [mul_one_div_cancel hDκ.ne']
  · change Dβ * (Real.exp (2 * β) - 1) ≤ κ ^ 4; rw [hexp, mul_div_cancel₀ _ hDβ.ne']

private lemma two_pow_le_two_pow_r {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- Every `(β, κ)` in `InBareWilsonPerimWindow N Nf` automatically lies in `InCoupledQCDWindow N Nf`
for ALL `N ≥ 3, N_f ≥ 1`, ensuring the infinite-volume bulk `ℤ⁴` limit `qcdBulkExpect` exists and
is exhaustion-independent at the exact same `(β, κ)`. -/
theorem inCoupledQCDWindow_of_inBareWilsonPerimWindow {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    InCoupledQCDWindow N Nf β κ := by
  rcases hW with ⟨hβ, hκ, hκW, hβW⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNf1 : (1 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
  have hNN35 : (1 : ℝ) ≤ (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNf1) (one_le_pow₀ hN1)
  have hNN44 : (1 : ℝ) ≤ (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNf1) (one_le_pow₀ hN1)
  have hκ1 : κ ≤ 1 := by
    have hD : (1 : ℝ) ≤ (2 : ℝ) ^ 164 * (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 164 := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  have he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hκ4_le1 : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1
  refine ⟨hβ.le, ?_, ?_, ?_, ?_⟩
  · have hcoef : 6 * ((2 : ℝ) ^ 32) ^ 4 ≤ (1 / 2) * ((2 : ℝ) ^ 168 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4) := by
      have h1 : 6 * ((2 : ℝ) ^ 32) ^ 4 ≤ (2 : ℝ) ^ 131 := by
        rw [← pow_mul]
        calc 6 * (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ 128 := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 128 by positivity]
          _ = (2 : ℝ) ^ 131 := by rw [← pow_add]
      have h2 : (2 : ℝ) ^ 132 ≤ (2 : ℝ) ^ 168 := two_pow_le_two_pow_r (by omega)
      have h3 : (2 : ℝ) ^ 132 = 2 * (2 : ℝ) ^ 131 := by rw [show 132 = 1 + 131 by rfl, pow_add, pow_one]
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoef he0; linarith
  · rw [abs_of_pos hκ]
    have h2 : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 164 := two_pow_le_two_pow_r (by omega)
    nlinarith [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
  · rw [abs_of_pos hκ]
    have h2 : (2 : ℝ) ^ 54 ≤ (2 : ℝ) ^ 164 := two_pow_le_two_pow_r (by omega)
    have h3 : 2 * (2 : ℝ) ^ 53 = (2 : ℝ) ^ 54 := by rw [show 54 = 1 + 53 by rfl, pow_add, pow_one]
    nlinarith
  · rw [abs_of_pos hκ]
    have hNN : (Nf : ℝ) * (N : ℝ) ≤ (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 :=
      mul_le_mul (le_self_pow₀ hNf1 (by omega)) (le_self_pow₀ hN1 (by omega)) (by positivity) (by positivity)
    have h2 : 2 * (2 : ℝ) ^ 62 ≤ (2 : ℝ) ^ 164 := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ 62 = (2 : ℝ) ^ 63 by rw [← pow_succ']]; exact two_pow_le_two_pow_r (by omega)
    have h1 : 2 * (2 : ℝ) ^ 62 * ((Nf : ℝ) * (N : ℝ)) ≤ (2 : ℝ) ^ 164 * ((Nf : ℝ) ^ 3 * (N : ℝ) ^ 5) :=
      mul_le_mul h2 hNN (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1 hκ.le]

/-- Every `(β, κ)` in `InBareWilsonPerimWindow N Nf` automatically lies in the pure-gauge
strong-coupling area-law window `InStrongCouplingWindow β` at the exact same `β`. -/
theorem inStrongCouplingWindow_of_inBareWilsonPerimWindow {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    InStrongCouplingWindow β :=
  inStrongCouplingWindow_of_inCoupledQCDWindow
    (inCoupledQCDWindow_of_inBareWilsonPerimWindow hN hNf hW) hW.1

private lemma window_aux_bounds {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf) {β κ : ℝ}
    (hW : InBareWilsonPerimWindow N Nf β κ) :
    Real.exp (2 * β) - 1 ≤ 1 / 4 ∧ κ ≤ 1 ∧ 4 * hopL1Bound N Nf κ ≤ 1 / 2 ∧
    19456 * ((2 : ℝ) ^ 129 * Real.exp 2 * superEps N Nf β κ) ≤ 1 := by
  rcases hW with ⟨hβ, hκ, hκW, hβW⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNf1 : (1 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
  have hNN35 : (1 : ℝ) ≤ (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNf1) (one_le_pow₀ hN1)
  have hNN44 : (1 : ℝ) ≤ (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNf1) (one_le_pow₀ hN1)
  have hκ1 : κ ≤ 1 := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 164)]
  have he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hβs : Real.exp (2 * β) - 1 ≤ 1 / 4 := by
    have hκ4 : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ1
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ 168 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]; exact two_pow_le_two_pow_r (by omega)
    nlinarith
  have hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2 := by
    unfold hopL1Bound; rw [abs_of_pos hκ]
    have hNN : (Nf : ℝ) * (N : ℝ) ^ 2 ≤ (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 :=
      mul_le_mul (le_self_pow₀ hNf1 (by omega)) (pow_le_pow_right₀ hN1 (by omega)) (by positivity) (by positivity)
    have h128 : (128 : ℝ) ≤ (2 : ℝ) ^ 164 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num]; exact two_pow_le_two_pow_r (by omega)
    have h1 : 128 * ((Nf : ℝ) * (N : ℝ) ^ 2) ≤ (2 : ℝ) ^ 164 * ((Nf : ℝ) ^ 3 * (N : ℝ) ^ 5) :=
      mul_le_mul h128 hNN (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1 hκ.le]
  have hexp2 : Real.exp 2 ≤ (2 : ℝ) ^ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
    have hehalf : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp 2 = Real.exp (((4 : ℕ) : ℝ) * (1 / 2)) := by norm_num
      _ = Real.exp (1 / 2) ^ 4 := Real.exp_nat_mul (1 / 2) 4
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) hehalf 4
  have hcoef : 19456 * ((2 : ℝ) ^ 129 * Real.exp 2) ≤ (2 : ℝ) ^ 148 := by
    calc 19456 * ((2 : ℝ) ^ 129 * Real.exp 2) ≤ (2 : ℝ) ^ 15 * ((2 : ℝ) ^ 129 * (2 : ℝ) ^ 4) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 148 := by rw [← pow_add, ← pow_add]
  have h2148 : (2 : ℝ) ^ 148 * superEps N Nf β κ ≤ 1 := by
    unfold superEps
    have hrew : (2 : ℝ) ^ 148 * (2 * max (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4)
        (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ)) =
      max ((2 : ℝ) ^ 149 * (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4))
        ((2 : ℝ) ^ 149 * (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ)) := by
      rw [← mul_assoc, show (2 : ℝ) ^ 148 * 2 = (2 : ℝ) ^ 149 by rw [← pow_succ], mul_max_of_nonneg _ _ (by positivity)]
    rw [hrew]; refine max_le ?_ ?_
    · have hA : (2 : ℝ) ^ 149 * (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4) =
          ((2 : ℝ) ^ 168 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 * (Real.exp (2 * β) - 1)) / κ ^ 4 := by
        rw [div_pow, mul_pow, mul_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
          show (16 : ℝ) ^ 4 = (2 : ℝ) ^ 16 by norm_num]
        have h2e : (2 : ℝ) ^ 149 * (2 : ℝ) ^ 3 * (2 : ℝ) ^ 16 = (2 : ℝ) ^ 168 := by rw [← pow_add, ← pow_add]
        calc (2 : ℝ) ^ 149 * ((2 : ℝ) ^ 3 * (Real.exp (2 * β) - 1) * ((2 : ℝ) ^ 16 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 / κ ^ 4))
            = ((2 : ℝ) ^ 149 * (2 : ℝ) ^ 3 * (2 : ℝ) ^ 16 * (Nf : ℝ) ^ 4 * (N : ℝ) ^ 4 * (Real.exp (2 * β) - 1)) / κ ^ 4 := by ring
          _ = _ := by rw [h2e]
      rw [hA]; exact (div_le_one (pow_pos hκ 4)).mpr hβW
    · have hB : (2 : ℝ) ^ 149 * (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ) =
          (2 : ℝ) ^ 164 * (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 * κ := by
        rw [mul_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, show (16 : ℝ) ^ 3 = (2 : ℝ) ^ 12 by norm_num]
        have h2e : (2 : ℝ) ^ 149 * (2 : ℝ) ^ 3 * (2 : ℝ) ^ 12 = (2 : ℝ) ^ 164 := by rw [← pow_add, ← pow_add]
        calc (2 : ℝ) ^ 149 * ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ 12 * (Nf : ℝ) ^ 3) * (N : ℝ) ^ 5 * κ)
            = (2 : ℝ) ^ 149 * (2 : ℝ) ^ 3 * (2 : ℝ) ^ 12 * (Nf : ℝ) ^ 3 * (N : ℝ) ^ 5 * κ := by ring
          _ = _ := by rw [h2e]
      rw [hB]; exact hκW
  refine ⟨hβs, hκ1, hH, ?_⟩
  have hse0 : 0 ≤ superEps N Nf β κ := superEps_nonneg N Nf hκ.le
  calc 19456 * ((2 : ℝ) ^ 129 * Real.exp 2 * superEps N Nf β κ)
      = (19456 * ((2 : ℝ) ^ 129 * Real.exp 2)) * superEps N Nf β κ := by ring
    _ ≤ (2 : ℝ) ^ 148 * superEps N Nf β κ := mul_le_mul_of_nonneg_right hcoef hse0
    _ ≤ 1 := h2148

end FixedCouplingWindow

/-! ### 2. Super-Polymer Tree-Sum Collapse & Kotecký–Preiss Convergence -/

section SuperPolymerKP

private def superContainingOrbit {L : Fin 4 → ℕ} (rp : RectParams L) (r₀ : Finset (OrbitAtom L)) :
    Finset (Finset (OrbitAtom L)) := by
  classical exact (SuperBox rp).filter fun S => r₀ ∈ atomComponents S

private lemma mem_superContainingOrbit {L : Fin 4 → ℕ} {rp : RectParams L} {r₀ S : Finset (OrbitAtom L)} :
    S ∈ superContainingOrbit rp r₀ ↔ S ∈ SuperBox rp ∧ r₀ ∈ atomComponents S := by
  classical simp [superContainingOrbit]

private lemma card_atomComponents_sum {L : Fin 4 → ℕ} {S : Finset (OrbitAtom L)} (hSub : S ⊆ allOrbitAtoms L) :
    S.card = ∑ γ ∈ atomComponents S, γ.card := by
  have hDisj : Set.PairwiseDisjoint (atomComponents S : Set (Finset (OrbitAtom L))) id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨v, hv⟩ := atomSites_nonempty (hSub (by rw [← biUnion_atomComponents S]; exact Finset.mem_biUnion.mpr ⟨γ₁, h₁, hp1⟩))
      exact atomComponents_compatible S γ₁ h₁ γ₂ h₂ hne (Or.inr (Finset.not_disjoint_iff.mpr
        ⟨v, Finset.mem_biUnion.mpr ⟨p, hp1, hv⟩, Finset.mem_biUnion.mpr ⟨p, hp2, hv⟩⟩))
  conv_lhs => rw [← biUnion_atomComponents S]
  simpa only [id_eq] using Finset.card_biUnion hDisj

private lemma superTree_orbit_le {L : Fin 4 → ℕ} {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    (rp : RectParams L) {β κ u : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) (hSmall : 19456 * u ≤ 1)
    (hCrossDom : ∀ γ₁ ∈ BulkBox L,
      ∑ r ∈ (BulkBox L).filter (crossRelS rp γ₁),
        (superEps N Nf β κ) ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 18944 * u * (γ₁.card : ℝ)) :
    ∀ r₀ ∈ BulkBox L,
      ∑ S ∈ superContainingOrbit rp r₀, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ) ≤
        (superEps N Nf β κ) ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := by
  obtain ⟨hβs, hκ1, hH, _⟩ := window_aux_bounds hN hNf hW
  set ε : ℝ := superEps N Nf β κ
  have hε0 : 0 ≤ ε := superEps_nonneg N Nf hW.2.1.le
  intro r₀ hr₀
  have hMap : ∀ S ∈ superContainingOrbit rp r₀,
      atomComponents S ∈ connSets (BulkBox L) (crossRelS rp) (BulkBox L).card r₀ := fun S hS => by
    rcases mem_superContainingOrbit.mp hS with ⟨hSB, hr₀S⟩
    have hSubP : atomComponents S ⊆ BulkBox L := fun γ hγ => atomComponents_mem_BulkBox (mem_SuperBox.mp hSB).1 hγ
    exact mem_connSets.mpr ⟨hSubP, hr₀S, Finset.card_le_card hSubP, fun γ hγ => (mem_SuperBox.mp hSB).2.2.2 r₀ hr₀S γ hγ⟩
  have hInj : Set.InjOn (atomComponents (L := L)) (superContainingOrbit rp r₀) := fun S₁ _ S₂ _ hEq => by
    rw [← biUnion_atomComponents S₁, ← biUnion_atomComponents S₂, hEq]
  calc ∑ S ∈ superContainingOrbit rp r₀, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ)
      ≤ ∑ S ∈ superContainingOrbit rp r₀, (∏ γ ∈ atomComponents S, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ atomComponents S, (γ.card : ℝ)) :=
        Finset.sum_le_sum fun S hS => by
          have hSB := (mem_superContainingOrbit.mp hS).1
          have hCS := card_atomComponents_sum (mem_SuperBox.mp hSB).1
          rw [one_mul, ← Nat.cast_sum, ← hCS, Finset.prod_pow_eq_pow_sum, ← hCS]
          exact mul_le_mul_of_nonneg_right (abs_zSuper_le hN hNf hW.1.le hβs hW.2.1 hκ1 hH rp hSB) (Real.exp_nonneg _)
    _ ≤ ∑ 𝒞 ∈ connSets (BulkBox L) (crossRelS rp) (BulkBox L).card r₀,
          (∏ γ ∈ 𝒞, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ 𝒞, (γ.card : ℝ)) := by
        classical
        rw [← Finset.sum_image (f := fun 𝒞 => (∏ γ ∈ 𝒞, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ 𝒞, (γ.card : ℝ))) hInj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun 𝒞 h𝒞 => by
            rcases Finset.mem_image.mp h𝒞 with ⟨S, hS, rfl⟩; exact hMap S hS)
          fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_nonneg _)
    _ ≤ ε ^ r₀.card * Real.exp ((1 + 1) * (r₀.card : ℝ)) :=
        sum_connSet_le (BulkBox L) (crossRelS rp) (fun _ _ => crosses_symm) Finset.card (fun γ => ε ^ γ.card)
          (fun _ _ => by positivity) 1 (fun γ₁ hγ₁ => by
            rw [show ((1 : ℝ) + 1) = 2 by norm_num]
            exact (hCrossDom γ₁ hγ₁).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) γ₁.card])) _ r₀ hr₀
    _ = ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := by norm_num

private lemma superIncompat_orbit_exists_comp {L : Fin 4 → ℕ} {rp : RectParams L}
    {S₀ S : Finset (OrbitAtom L)} (hS₀ : S₀ ∈ SuperBox rp) (hS : S ∈ SuperBox rp)
    (hInc : superIncompat rp S₀ S) :
    ∃ γ₁ ∈ atomComponents S₀, ∃ r₀ ∈ atomComponents S, bulkIncompatR γ₁ r₀ ∨ crossRelS rp γ₁ r₀ := by
  by_cases hEdge : ∃ γ₁ ∈ atomComponents S₀, ∃ r₀ ∈ atomComponents S, bulkIncompatR γ₁ r₀
  · rcases hEdge with ⟨γ₁, h₁, r₀, h₂, h⟩; exact ⟨γ₁, h₁, r₀, h₂, Or.inl h⟩
  · push Not at hEdge
    rcases hInc with hI | hCr
    · rcases hI with rfl | hNdisj
      · obtain ⟨p, hp⟩ := (mem_SuperBox.mp hS₀).2.1; rw [← biUnion_atomComponents S₀] at hp
        rcases Finset.mem_biUnion.mp hp with ⟨γ₁, hγ₁, _⟩
        exact absurd (bulkIncompatR_refl γ₁) (hEdge γ₁ hγ₁ γ₁ hγ₁)
      · rcases Finset.not_disjoint_iff.mp hNdisj with ⟨v, hv1, hv2⟩
        rcases Finset.mem_biUnion.mp hv1 with ⟨p, hp, hvp⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨q, hq, hvq⟩
        rw [← biUnion_atomComponents S₀] at hp; rw [← biUnion_atomComponents S] at hq
        rcases Finset.mem_biUnion.mp hp with ⟨γ₁, h₁, hp₁⟩; rcases Finset.mem_biUnion.mp hq with ⟨r₀, h₂, hq₂⟩
        exact absurd (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_biUnion.mpr ⟨p, hp₁, hvp⟩,
          Finset.mem_biUnion.mpr ⟨q, hq₂, hvq⟩⟩)) (hEdge γ₁ h₁ r₀ h₂)
    · have hDisjT : ∀ A ∈ atomComponents S₀, ∀ B ∈ atomComponents S, Disjoint (touchIdx rp A) (touchIdx rp B) :=
        fun A hA B hB => Finset.disjoint_left.mpr fun k hk1 hk2 =>
          hEdge A hA B hB (Or.inr (Finset.not_disjoint_iff.mpr
            ⟨rectVertAt rp ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk1).1⟩,
              (Finset.mem_filter.mp hk1).2.2, (Finset.mem_filter.mp hk2).2.2⟩))
      rw [crossRelS, show S₀ = (atomComponents S₀).biUnion id from (biUnion_atomComponents S₀).symm,
        show S = (atomComponents S).biUnion id from (biUnion_atomComponents S).symm,
        touchIdx_biUnion, touchIdx_biUnion] at hCr
      simp only [id_eq] at hCr
      rw [crosses_biUnion_iff _ _ (mem_SuperBox.mp hS₀).2.2.2 _ (fun A hA => Finset.disjoint_right.mpr fun k hk hA' => by
        rcases Finset.mem_biUnion.mp hk with ⟨B, hB, hkB⟩; exact Finset.disjoint_left.mp (hDisjT A hA B hB) hA' hkB)] at hCr
      rcases hCr with ⟨γ₁, hγ₁, hCr1⟩; have hCr1' := crosses_symm hCr1
      rw [crosses_biUnion_iff _ _ (mem_SuperBox.mp hS).2.2.2 _ (fun B hB => (hDisjT γ₁ hγ₁ B hB).symm)] at hCr1'
      rcases hCr1' with ⟨r₀, hr₀, hCr2⟩; exact ⟨γ₁, hγ₁, r₀, hr₀, Or.inr (crosses_symm hCr2)⟩

private lemma superBox_kp_orbit {L : Fin 4 → ℕ} {N Nf : ℕ} (rp : RectParams L) {β κ ε u : ℝ}
    (hε0 : 0 ≤ ε) (hSmall : 19456 * u ≤ 1)
    (hIncDom : ∀ γ₁ ∈ BulkBox L, ∑ r ∈ (BulkBox L).filter (bulkIncompatR γ₁),
      ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 512 * u * (γ₁.card : ℝ))
    (hCrossDom : ∀ γ₁ ∈ BulkBox L, ∑ r ∈ (BulkBox L).filter (crossRelS rp γ₁),
      ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 18944 * u * (γ₁.card : ℝ))
    (hTree : ∀ r₀ ∈ BulkBox L, ∑ S ∈ superContainingOrbit rp r₀, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ) ≤
      ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ))) :
    KoteckyPreissCond (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (fun S => (S.card : ℝ)) (SuperBox rp) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun S₀ hS₀ => ?_⟩
  have hSubNb : closedNbhd (superIncompat rp) (SuperBox rp) S₀ ⊆
      (atomComponents S₀).biUnion fun γ₁ =>
        ((BulkBox L).filter fun r₀ => bulkIncompatR γ₁ r₀ ∨ crossRelS rp γ₁ r₀).biUnion fun r₀ =>
          superContainingOrbit rp r₀ := fun S hS => by
    rcases Finset.mem_filter.mp hS with ⟨hSB, hInc⟩
    rcases superIncompat_orbit_exists_comp hS₀ hSB hInc with ⟨γ₁, hγ₁, r₀, hr₀, h⟩
    exact Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, Finset.mem_biUnion.mpr ⟨r₀,
      Finset.mem_filter.mpr ⟨atomComponents_mem_BulkBox (mem_SuperBox.mp hSB).1 hr₀, h⟩,
      mem_superContainingOrbit.mpr ⟨hSB, hr₀⟩⟩⟩
  simp_rw [Complex.norm_real, Real.norm_eq_abs]
  calc ∑ S ∈ closedNbhd (superIncompat rp) (SuperBox rp) S₀, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ)
      ≤ ∑ γ₁ ∈ atomComponents S₀, ∑ r₀ ∈ (BulkBox L).filter (fun r₀ => bulkIncompatR γ₁ r₀ ∨ crossRelS rp γ₁ r₀),
          ∑ S ∈ superContainingOrbit rp r₀, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSubNb fun _ _ _ => by positivity).trans
          ((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
            (Finset.sum_le_sum fun _ _ => SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity))
    _ ≤ ∑ γ₁ ∈ atomComponents S₀, ∑ r₀ ∈ (BulkBox L).filter (fun r₀ => bulkIncompatR γ₁ r₀ ∨ crossRelS rp γ₁ r₀),
          ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r₀ hr₀ => hTree r₀ (Finset.mem_filter.mp hr₀).1
    _ ≤ ∑ γ₁ ∈ atomComponents S₀, (γ₁.card : ℝ) := Finset.sum_le_sum fun γ₁ hγ₁ => by
        have hγ₁Box := atomComponents_mem_BulkBox (mem_SuperBox.mp hS₀).1 hγ₁
        have hU : (BulkBox L).filter (fun r₀ => bulkIncompatR γ₁ r₀ ∨ crossRelS rp γ₁ r₀) ⊆
            (BulkBox L).filter (bulkIncompatR γ₁) ∪ (BulkBox L).filter (crossRelS rp γ₁) := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hB, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h2⟩)
        have hUI := Finset.sum_union_inter (s₁ := (BulkBox L).filter (bulkIncompatR γ₁))
          (s₂ := (BulkBox L).filter (crossRelS rp γ₁)) (f := fun r₀ => ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)))
        have hnn : 0 ≤ ∑ r₀ ∈ (BulkBox L).filter (bulkIncompatR γ₁) ∩ (BulkBox L).filter (crossRelS rp γ₁),
            ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
        have h1 := hIncDom γ₁ hγ₁Box; have h2 := hCrossDom γ₁ hγ₁Box
        exact (Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => by positivity).trans (by nlinarith)
    _ = (S₀.card : ℝ) := by rw [← Nat.cast_sum, ← card_atomComponents_sum (mem_SuperBox.mp hS₀).1]

/-- **Volume-Uniform & Loop-Size-Uniform Kotecký–Preiss Convergence and Touching-Cluster Bounds
for 4D `SU(N)` (`N ≥ 3`) Dynamical Wilson-Fermion Lattice QCD (`∀ N_f ≥ 1`).** -/
theorem koteckyPreissCond_bareWilson_and_touch_bounds {L : Fin 4 → ℕ} {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    (rp : RectParams L) {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    KoteckyPreissCond (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (fun S => (S.card : ℝ)) (SuperBox rp) ∧
    KoteckyPreissCond (@bulkIncompatR L) (fun γ => (zBulk N Nf β κ γ : ℂ)) (fun γ => (γ.card : ℝ)) (BulkBox L) ∧
    (∑ S ∈ SuperTouchC rp, |zSuper rp N Nf β κ S| * Real.exp (S.card : ℝ)) ≤ (1 / 4) * (rp.perim : ℝ) ∧
    (∑ γ ∈ BulkTouchC rp, |zBulk N Nf β κ γ| * Real.exp (γ.card : ℝ)) ≤ (1 / 4) * (rp.perim : ℝ) := by
  obtain ⟨hβs, hκ1, hH, hSmall⟩ := window_aux_bounds hN hNf hW
  set ε : ℝ := superEps N Nf β κ
  have hε0 : 0 ≤ ε := superEps_nonneg N Nf hW.2.1.le
  set u : ℝ := (2 : ℝ) ^ 129 * Real.exp 2 * ε
  have hu0 : 0 ≤ u := by positivity
  have huHalf : u ≤ 1 / 2 := by linarith
  obtain ⟨hPinned2, hIncDom⟩ := pinned_e2_and_incompat_dom_orbit L hε0 rfl huHalf
  have hCrossDom := crossDom_rectLoop_orbit rp hε0 rfl huHalf
  have hTree := superTree_orbit_le hN hNf rp hW hSmall hCrossDom
  have hBulkLe : ∀ γ ∈ BulkBox L, |zBulk N Nf β κ γ| * Real.exp (γ.card : ℝ) ≤ ε ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
    fun γ hγ => mul_le_mul
      ((abs_zBulk_le hW.1.le hβs hH (mem_BulkBox.mp hγ).1).trans
        (pow_le_pow_left₀ (bulkEps_nonneg hW.1.le N Nf κ) (bulkEps_le_superEps hN hNf hW.1.le hW.2.1 hκ1) _))
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (Real.exp_nonneg _) (by positivity)
  have hKP_super := superBox_kp_orbit rp hε0 hSmall hIncDom hCrossDom hTree
  have hKP_bulk : KoteckyPreissCond (@bulkIncompatR L) (fun γ => (zBulk N Nf β κ γ : ℂ))
      (fun γ => (γ.card : ℝ)) (BulkBox L) := by
    refine ⟨fun _ _ => Nat.cast_nonneg _, fun γ₀ hγ₀ => ?_⟩
    simp_rw [Complex.norm_real, Real.norm_eq_abs]
    calc ∑ γ ∈ closedNbhd (@bulkIncompatR L) (BulkBox L) γ₀, |zBulk N Nf β κ γ| * Real.exp (γ.card : ℝ)
        ≤ ∑ γ ∈ (BulkBox L).filter (bulkIncompatR γ₀), ε ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum fun γ hγ => hBulkLe γ (Finset.mem_filter.mp hγ).1
      _ ≤ 512 * u * (γ₀.card : ℝ) := hIncDom γ₀ hγ₀
      _ ≤ (γ₀.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) γ₀.card]
  have hVertSum : ∑ k : Fin rp.perim,
      ∑ q₀ ∈ (allOrbitAtoms L).filter (fun q => rectVertAt rp k ∈ atomSites q),
        ∑ r₀ ∈ (BulkBox L).filter (fun r => q₀ ∈ r), ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) ≤
      (1 / 4) * (rp.perim : ℝ) := by
    calc _ ≤ ∑ _k : Fin rp.perim, (128 * u) := Finset.sum_le_sum fun k _ =>
          (Finset.sum_le_sum fun q₀ hq₀ => hPinned2 q₀ (Finset.mem_filter.mp hq₀).1).trans (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hc : (((allOrbitAtoms L).filter fun q => rectVertAt rp k ∈ atomSites q).card : ℝ) ≤ 32 := by
              exact_mod_cast card_atomsTouchingSite_le (rectVertAt rp k)
            nlinarith)
      _ = (128 * u) * (rp.perim : ℝ) := by simp [mul_comm]
      _ ≤ (1 / 4) * (rp.perim : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hKP_super, hKP_bulk, ?_, ?_⟩
  · have hSubST : SuperTouchC rp ⊆ (Finset.univ : Finset (Fin rp.perim)).biUnion fun k =>
        ((allOrbitAtoms L).filter fun q => rectVertAt rp k ∈ atomSites q).biUnion fun q₀ =>
          ((BulkBox L).filter fun r => q₀ ∈ r).biUnion fun r₀ => superContainingOrbit rp r₀ := fun S hS => by
      rcases Finset.mem_filter.mp hS with ⟨hSB, ⟨idx, hidx⟩⟩
      rcases Finset.mem_filter.mp hidx with ⟨_, hLt, hV⟩
      rcases Finset.mem_biUnion.mp hV with ⟨q₀, hq₀S, hvq₀⟩
      rw [← biUnion_atomComponents S] at hq₀S
      rcases Finset.mem_biUnion.mp hq₀S with ⟨r₀, hr₀S, hq₀r₀⟩
      exact Finset.mem_biUnion.mpr ⟨⟨idx, hLt⟩, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨(mem_SuperBox.mp hSB).1 (by rw [← biUnion_atomComponents S]; exact Finset.mem_biUnion.mpr ⟨r₀, hr₀S, hq₀r₀⟩), hvq₀⟩,
          Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_filter.mpr ⟨atomComponents_mem_BulkBox (mem_SuperBox.mp hSB).1 hr₀S, hq₀r₀⟩,
            mem_superContainingOrbit.mpr ⟨hSB, hr₀S⟩⟩⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubST fun _ _ _ => by positivity).trans
      (((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
        (Finset.sum_le_sum fun _ _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
          (Finset.sum_le_sum fun _ _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
            (Finset.sum_le_sum fun r₀ hr₀ => hTree r₀ (Finset.mem_filter.mp hr₀).1)))).trans hVertSum)
  · have hSubT : BulkTouchC rp ⊆ (Finset.univ : Finset (Fin rp.perim)).biUnion fun k =>
        ((allOrbitAtoms L).filter fun q => rectVertAt rp k ∈ atomSites q).biUnion fun q₀ =>
          (BulkBox L).filter fun r => q₀ ∈ r := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hBox, ⟨idx, hidx⟩⟩
      rcases Finset.mem_filter.mp hidx with ⟨_, hLt, hV⟩
      rcases Finset.mem_biUnion.mp hV with ⟨q₀, hq₀γ, hvq₀⟩
      exact Finset.mem_biUnion.mpr ⟨⟨idx, hLt⟩, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨(mem_BulkBox.mp hBox).1 hq₀γ, hvq₀⟩,
          Finset.mem_filter.mpr ⟨hBox, hq₀γ⟩⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubT fun _ _ _ => by positivity).trans
      (((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
        (Finset.sum_le_sum fun _ _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
          (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r hr => hBulkLe r (Finset.mem_filter.mp hr).1))).trans hVertSum)

end SuperPolymerKP

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
