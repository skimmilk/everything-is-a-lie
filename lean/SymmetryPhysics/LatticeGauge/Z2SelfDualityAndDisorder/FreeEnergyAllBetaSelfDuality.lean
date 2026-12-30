/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.TorusInteriorComparison

/-!
# Exact Infinite-Volume Free-Energy Self-Duality for 4D Pure `ℤ₂` LGT at Every `β > 0`

Builds on `PlaqPartitionFekete.lean` and `TorusInteriorComparison.lean` to prove, with NO
small-`β` or large-`β` restriction:

1. **Free-BC and Periodic-Torus `T⁴(L)` Free-Energy Convergence (`∀ β ≥ 0`):**
   Via exact boundary-plaquette counting `O(∑_μ 1 / L_μ) → 0`, both the free-BC box partition
   function `Z4D L β` and the untwisted periodic 4-torus partition function `Z_T4 L β 0` (summing
   over all link configurations including all `16` flat holonomy sectors) have per-site free-energy
   density converging to `z2FreeEnergyAllBeta β` along ANY growing 4D box/torus sequence `LSeq k`
   with `∀ μ, LSeq k μ → ∞`. Inside the strong-coupling window `2^28 * tanh β < 1`,
   `z2FreeEnergyAllBeta β = LatticeFreeEnergy.z2FreeEnergyDensity β`.
2. **Exact Infinite-Volume Kramers–Wannier / Wegner Free-Energy Self-Duality (`∀ β > 0`):**
   Combining periodic-torus convergence with the exact `T⁴(L)` gauging sandwich (`Z_T4` untwisted
   at `β` vs `Z_T4` untwisted at `dualBeta β` via the `64` twisted `H²(T⁴; ℤ₂)` sectors):
   - Per site (`N = ∏ μ, L μ` sites):
     `z2FreeEnergyAllBeta β = z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β))`.
   - Per plaquette (`6 N` plaquettes):
     `z2FreeEnergyPerPlaqAllBeta β = z2FreeEnergyPerPlaqAllBeta (dualBeta β) + (1 / 2) * Real.log (Real.sinh (2 * β))`.
3. **Exact Large-`β` Free-Energy Asymptotics (`2^28 * exp(-2β) < 1`):**
   `|z2FreeEnergyAllBeta β - (6 * β - 3 * Real.log 2)| ≤ cubeAsympConst * (Real.exp (-2 * β)) ^ 6`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open Filter Topology
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

private lemma tendsto_prod_ratio_one (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) (c : ℤ) :
    Tendsto (fun k => (∏ μ : Fin 4, ((LSeq k μ : ℝ) + (c : ℝ))) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds 1) := by
  have hCoord : ∀ μ : Fin 4,
      Tendsto (fun k => ((LSeq k μ : ℝ) + (c : ℝ)) / (LSeq k μ : ℝ)) atTop (nhds 1) := fun μ => by
    have h1 : Tendsto (fun k => (1 : ℝ) + (c : ℝ) / (LSeq k μ : ℝ)) atTop (nhds 1) := by
      simpa only [add_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (c : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow μ)))
    refine h1.congr' ?_
    filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
    have hpos : (LSeq k μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  have hP : Tendsto (fun k => ∏ μ : Fin 4, (((LSeq k μ : ℝ) + (c : ℝ)) / (LSeq k μ : ℝ))) atTop (nhds 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.univ : Finset (Fin 4)) fun μ _ => hCoord μ
  exact hP.congr fun k => by rw [Finset.prod_div_distrib]

/-- **Unconditional Free-BC Infinite-Volume Free-Energy Density (`∀ β ≥ 0`):**
for EVERY `β ≥ 0` (no small-`β` or large-`β` restriction) and ANY growing 4D box sequence `LSeq`,
`Real.log (Z4D (LSeq k) β) / (∏ μ, LSeq k μ) → z2FreeEnergyAllBeta β`. -/
theorem tendsto_freeBC_freeEnergy_all_beta {β : ℝ} (hβ : 0 ≤ β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
  have hHalf := tendsto_halfOpen_freeEnergy_all_beta hβ LSeq hGrow
  have hErr : Tendsto (fun k =>
      β * (6 * ((∏ μ : Fin 4, ((LSeq k μ : ℝ) + 1)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) - 1)))
      atTop (nhds 0) := by
    simpa only [Int.cast_one, sub_self, mul_zero] using
      (((tendsto_prod_ratio_one LSeq hGrow 1).sub_const 1).const_mul 6).const_mul β
  have hHi : Tendsto (fun k =>
      Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) +
      β * (6 * ((∏ μ : Fin 4, ((LSeq k μ : ℝ) + 1)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) - 1)))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
    simpa only [add_zero] using hHalf.add hErr
  have hEvPos : ∀ᶠ k in atTop, ∀ μ : Fin 4, 1 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 1, (hGrow 1).eventually_ge_atTop 1,
      (hGrow 2).eventually_ge_atTop 1, (hGrow 3).eventually_ge_atTop 1] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hHalf hHi ?_ ?_
  · filter_upwards [hEvPos] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)
    exact div_le_div_of_nonneg_right (Real.log_le_log (Z_plaq_pos hβ _) (Z4D_bounds_halfOpen hβ (LSeq k)).1) hVpos.le
  · filter_upwards [hEvPos] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hk μ)
    have hZpos : 0 < Z4D (LSeq k) β := lt_of_lt_of_le (Z_plaq_pos hβ _) (Z4D_bounds_halfOpen hβ (LSeq k)).1
    have hLog := Real.log_le_log hZpos (Z4D_bounds_halfOpen hβ (LSeq k)).2
    rw [Real.log_mul (Real.exp_pos _).ne' (Z_plaq_pos hβ _).ne', Real.log_exp] at hLog
    have hLeP : 6 * ∏ μ : Fin 4, LSeq k μ ≤ 6 * ∏ μ : Fin 4, (LSeq k μ + 1) :=
      Nat.mul_le_mul_left 6 (Finset.prod_le_prod' fun μ _ => Nat.le_succ _)
    have hCast : ((6 * (∏ μ : Fin 4, (LSeq k μ + 1)) - 6 * (∏ μ : Fin 4, LSeq k μ) : ℕ) : ℝ) =
        6 * (∏ μ : Fin 4, ((LSeq k μ : ℝ) + 1) - ∏ μ : Fin 4, (LSeq k μ : ℝ)) := by
      rw [Nat.cast_sub hLeP, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
    rw [hCast] at hLog
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
    have hAlg : (β * (6 * (∏ μ : Fin 4, ((LSeq k μ : ℝ) + 1) - ∏ μ : Fin 4, (LSeq k μ : ℝ))) +
        Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) =
        Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) +
        β * (6 * ((∏ μ : Fin 4, ((LSeq k μ : ℝ) + 1)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) - 1)) := by
      field_simp [hVpos.ne']; ring
    linarith

/-- **Unconditional Periodic 4-Torus `T⁴(L)` Free-Energy Density (`∀ β ≥ 0`):**
for EVERY `β ≥ 0` and ANY growing periodic 4-torus sequence `LSeq` (`∀ μ, LSeq k μ → ∞`), the
untwisted periodic-torus free-energy density converges to `z2FreeEnergyAllBeta β`, matching free BC. -/
theorem tendsto_torus_freeEnergy_all_beta {β : ℝ} (hβ : 0 ≤ β)
    (LSeq : ℕ → (Fin 4 → ℕ)) [∀ k μ, NeZero (LSeq k μ)]
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (Z_T4 (LSeq k) β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
  let LInt : ℕ → (Fin 4 → ℕ) := fun k μ => LSeq k μ - 1
  have hGrowInt : ∀ μ : Fin 4, Tendsto (fun k => LInt k μ) atTop atTop := fun μ =>
    (tendsto_sub_atTop_nat 1).comp (hGrow μ)
  have hHalfInt := tendsto_halfOpen_freeEnergy_all_beta hβ LInt hGrowInt
  have hRatio := tendsto_prod_ratio_one LSeq hGrow (-1)
  have hEv2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 2, (hGrow 1).eventually_ge_atTop 2,
      (hGrow 2).eventually_ge_atTop 2, (hGrow 3).eventually_ge_atTop 2] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  have hLo : Tendsto (fun k =>
      ((∏ μ : Fin 4, ((LSeq k μ : ℝ) + (-1 : ℤ))) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / (∏ μ : Fin 4, (LInt k μ : ℝ))))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
    simpa only [one_mul] using hRatio.mul hHalfInt
  have hErr : Tendsto (fun k =>
      β * (6 * (1 - (∏ μ : Fin 4, ((LSeq k μ : ℝ) + (-1 : ℤ))) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))))
      atTop (nhds 0) := by
    simpa only [sub_self, mul_zero] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hRatio)).const_mul 6).const_mul β
  have hHi : Tendsto (fun k =>
      ((∏ μ : Fin 4, ((LSeq k μ : ℝ) + (-1 : ℤ))) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / (∏ μ : Fin 4, (LInt k μ : ℝ))) +
      β * (6 * (1 - (∏ μ : Fin 4, ((LSeq k μ : ℝ) + (-1 : ℤ))) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
    simpa only [add_zero] using hLo.add hErr
  have hIntCast : ∀ k, (∀ μ, 2 ≤ LSeq k μ) →
      (∏ μ : Fin 4, (LInt k μ : ℝ)) = ∏ μ : Fin 4, ((LSeq k μ : ℝ) + (-1 : ℤ)) := fun k hk =>
    Finset.prod_congr rfl fun μ _ => by
      dsimp only [LInt]; rw [Nat.cast_sub (by have := hk μ; omega)]; norm_num; ring
  have h6 : Nat.choose 4 2 = 6 := by decide
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi ?_ ?_
  · filter_upwards [hEv2] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (by have := hk μ; omega)
    have hVIpos : (0 : ℝ) < ∏ μ : Fin 4, (LInt k μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (by dsimp only [LInt]; have := hk μ; omega)
    rw [← hIntCast k hk, show ((∏ μ : Fin 4, (LInt k μ : ℝ)) / ∏ μ : Fin 4, (LSeq k μ : ℝ)) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / ∏ μ : Fin 4, (LInt k μ : ℝ)) =
        Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / ∏ μ : Fin 4, (LSeq k μ : ℝ) by
      field_simp [hVpos.ne', hVIpos.ne']]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Z_plaq_pos hβ _) (Z_T4_bounds_interior_halfOpen (LSeq k) hk hβ).1) hVpos.le
  · filter_upwards [hEv2] with k hk
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (by have := hk μ; omega)
    have hVIpos : (0 : ℝ) < ∏ μ : Fin 4, (LInt k μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (by dsimp only [LInt]; have := hk μ; omega)
    have hLog := Real.log_le_log (Z_T4_pos (LSeq k) β 0) (Z_T4_bounds_interior_halfOpen (LSeq k) hk hβ).2
    rw [Real.log_mul (Real.exp_pos _).ne' (Z_plaq_pos hβ _).ne', Real.log_exp] at hLog
    have hCardC2 : Fintype.card (Cell (LSeq k) 2) = 6 * ∏ μ : Fin 4, LSeq k μ := by
      rw [card_cell, card_vertex, h6]
    have hLeC : (halfOpenBoxPlaqs (LInt k)).card ≤ Fintype.card (Cell (LSeq k) 2) := by
      rw [card_halfOpenBoxPlaqs, hCardC2]
      exact Nat.mul_le_mul_left 6 (Finset.prod_le_prod' fun μ _ => Nat.sub_le _ _)
    have hCast : ((Fintype.card (Cell (LSeq k) 2) - (halfOpenBoxPlaqs (LInt k)).card : ℕ) : ℝ) =
        6 * (∏ μ : Fin 4, (LSeq k μ : ℝ) - ∏ μ : Fin 4, (LInt k μ : ℝ)) := by
      rw [Nat.cast_sub hLeC, hCardC2, card_halfOpenBoxPlaqs, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_prod, Nat.cast_prod, Nat.cast_ofNat]; ring
    rw [hCast] at hLog
    rw [← hIntCast k hk, show ((∏ μ : Fin 4, (LInt k μ : ℝ)) / ∏ μ : Fin 4, (LSeq k μ : ℝ)) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / ∏ μ : Fin 4, (LInt k μ : ℝ)) =
        Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / ∏ μ : Fin 4, (LSeq k μ : ℝ) by
      field_simp [hVpos.ne', hVIpos.ne']]
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
    have hAlg : (β * (6 * (∏ μ : Fin 4, (LSeq k μ : ℝ) - ∏ μ : Fin 4, (LInt k μ : ℝ))) +
        Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) =
        Real.log (Z_plaq (halfOpenBoxPlaqs (LInt k)) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) +
        β * (6 * (1 - (∏ μ : Fin 4, (LInt k μ : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))) := by
      field_simp [hVpos.ne']; ring
    linarith

/-- Inside the strong-coupling polymer window `2^28 * tanh β < 1`, `z2FreeEnergyAllBeta β`
equals `LatticeFreeEnergy.z2FreeEnergyDensity β` identically. -/
theorem z2FreeEnergyAllBeta_eq_z2FreeEnergyDensity {β : ℝ} (hβ : 0 ≤ β)
    (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    z2FreeEnergyAllBeta β = LatticeFreeEnergy.z2FreeEnergyDensity β :=
  tendsto_nhds_unique
    (tendsto_freeBC_freeEnergy_all_beta hβ (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1))
    (tendsto_z2_4d_freeEnergyDensity hβ hHighT (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1)).1

/-- Per-plaquette infinite-volume free-energy density `f_plaq(β) = f(β) / 6` (`∀ β ≥ 0`). -/
def z2FreeEnergyPerPlaqAllBeta (β : ℝ) : ℝ := z2FreeEnergyAllBeta β / 6

/-- **Exact Infinite-Volume Kramers–Wannier / Wegner Free-Energy Self-Duality (`∀ β > 0`):**
for EVERY coupling `β > 0`, the infinite-volume per-site free-energy density (agreed upon by free BC
and periodic `T⁴(L)` BC) satisfies:
`z2FreeEnergyAllBeta β = z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β))`,
and per plaquette:
`z2FreeEnergyPerPlaqAllBeta β = z2FreeEnergyPerPlaqAllBeta (dualBeta β) + (1 / 2) * Real.log (Real.sinh (2 * β))`. -/
theorem z2FreeEnergyAllBeta_self_duality {β : ℝ} (hβ : 0 < β) :
    z2FreeEnergyAllBeta β = z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β)) ∧
    z2FreeEnergyPerPlaqAllBeta β =
      z2FreeEnergyPerPlaqAllBeta (dualBeta β) + (1 / 2 : ℝ) * Real.log (Real.sinh (2 * β)) := by
  let LSeq : ℕ → (Fin 4 → ℕ) := fun n _ => n + 2
  have _ : ∀ n μ, NeZero (LSeq n μ) := fun _ _ => ⟨Nat.succ_ne_zero _⟩
  have hGrow : ∀ μ : Fin 4, Tendsto (fun n => LSeq n μ) atTop atTop := fun _ => tendsto_add_atTop_nat 2
  have hLim1 := tendsto_torus_freeEnergy_all_beta hβ.le LSeq hGrow
  have hLim2 := tendsto_torus_freeEnergy_all_beta (dualBeta_pos hβ).le LSeq hGrow
  have hSinhPos : 0 < Real.sinh (2 * β) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(2 * β) < 2 * β by linarith)]
  have hVolGrow : Tendsto (fun n : ℕ => ∏ μ : Fin 4, (LSeq n μ : ℝ)) atTop atTop := by
    have h1 : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ≤ ∏ μ : Fin 4, (LSeq n μ : ℝ) := fun n => by
      rw [Fin.prod_univ_four]; dsimp only [LSeq]
      have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by nlinarith
      have h3 : ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≤
          ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by nlinarith
      nlinarith
    exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hLog8Zero : Tendsto (fun n : ℕ => Real.log 8 / (∏ μ : Fin 4, (LSeq n μ : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hVolGrow
  have hLo : Tendsto (fun n : ℕ => Real.log (Z_T4 (LSeq n) β 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) -
      Real.log 8 / (∏ μ : Fin 4, (LSeq n μ : ℝ))) atTop (nhds (z2FreeEnergyAllBeta β)) := by
    simpa only [sub_zero] using hLim1.sub hLog8Zero
  have hHi : Tendsto (fun n : ℕ => Real.log (Z_T4 (LSeq n) β 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) +
      Real.log 8 / (∏ μ : Fin 4, (LSeq n μ : ℝ))) atTop (nhds (z2FreeEnergyAllBeta β)) := by
    simpa only [add_zero] using hLim1.add hLog8Zero
  have hMid : Tendsto (fun n : ℕ =>
      Real.log (Z_T4 (LSeq n) (dualBeta β) 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) +
        3 * Real.log (Real.sinh (2 * β)))
      atTop (nhds (z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β)))) :=
    hLim2.add tendsto_const_nhds
  have hMidEq : Tendsto (fun n : ℕ =>
      Real.log (Z_T4 (LSeq n) (dualBeta β) 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) +
        3 * Real.log (Real.sinh (2 * β)))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
    have hVeq : ∀ n, (Fintype.card (Vertex (LSeq n)) : ℝ) = ∏ μ : Fin 4, (LSeq n μ : ℝ) := fun n => by
      rw [card_vertex, Nat.cast_prod]
    have h2eq : ∀ n, (3 * (∏ μ : Fin 4, (LSeq n μ : ℝ)) * Real.log (Real.sinh (2 * β)) +
        Real.log (Z_T4 (LSeq n) (dualBeta β) 0)) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) =
        Real.log (Z_T4 (LSeq n) (dualBeta β) 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) +
        3 * Real.log (Real.sinh (2 * β)) := fun n => by
      have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq n μ : ℝ) :=
        Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)
      field_simp [hVpos.ne']; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi (fun n => ?_) (fun n => ?_)
    · have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq n μ : ℝ) :=
        Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)
      have hLog := Real.log_le_log (mul_pos (by norm_num) (Z_T4_pos _ _ _)) (Z_T4_self_duality_sandwich (LSeq n) hβ).1
      rw [Real.log_mul (by norm_num : (1 / 8 : ℝ) ≠ 0) (Z_T4_pos _ _ _).ne',
        Real.log_mul (pow_pos hSinhPos _).ne' (Z_T4_pos _ _ _).ne',
        Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        Nat.cast_mul, Nat.cast_ofNat, hVeq n] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
      rw [h2eq n] at hDiv
      linarith [show (-Real.log 8 + Real.log (Z_T4 (LSeq n) β 0)) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) =
        Real.log (Z_T4 (LSeq n) β 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) - Real.log 8 / (∏ μ : Fin 4, (LSeq n μ : ℝ)) by ring]
    · have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq n μ : ℝ) :=
        Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)
      have hLog := Real.log_le_log (mul_pos (pow_pos hSinhPos _) (Z_T4_pos _ _ _)) (Z_T4_self_duality_sandwich (LSeq n) hβ).2
      rw [Real.log_mul (pow_pos hSinhPos _).ne' (Z_T4_pos _ _ _).ne',
        Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Z_T4_pos _ _ _).ne',
        Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, hVeq n] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
      rw [h2eq n] at hDiv
      linarith [show (Real.log 8 + Real.log (Z_T4 (LSeq n) β 0)) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) =
        Real.log (Z_T4 (LSeq n) β 0) / (∏ μ : Fin 4, (LSeq n μ : ℝ)) + Real.log 8 / (∏ μ : Fin 4, (LSeq n μ : ℝ)) by ring]
  have hEq : z2FreeEnergyAllBeta β = z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β)) :=
    tendsto_nhds_unique hMidEq hMid
  exact ⟨hEq, by unfold z2FreeEnergyPerPlaqAllBeta; linarith⟩

/-- **Exact Large-`β` Free-Energy Asymptotics via Self-Duality (`2^28 * exp(-2β) < 1`):**
`|z2FreeEnergyAllBeta β - (6 * β - 3 * Real.log 2)| ≤ cubeAsympConst * (Real.exp (-2 * β)) ^ 6`. -/
theorem z2FreeEnergyAllBeta_large_beta_asymptotics {β : ℝ} (hβ : 0 < β)
    (hLarge : (2 : ℝ) ^ 28 * Real.exp (-2 * β) < 1) :
    |z2FreeEnergyAllBeta β - (6 * β - 3 * Real.log 2)| ≤
      cubeAsympConst * (Real.exp (-2 * β)) ^ 6 := by
  have hβ' : 0 < dualBeta β := dualBeta_pos hβ
  have hHT : (2 : ℝ) ^ 28 * Real.tanh (dualBeta β) < 1 := by rwa [tanh_dualBeta hβ]
  have hAsymp := (z2FreeEnergyDensity_asymptotics_and_pos hβ'.le hHT).1
  rw [← z2FreeEnergyAllBeta_eq_z2FreeEnergyDensity hβ'.le hHT, tanh_dualBeta hβ] at hAsymp
  have hDual := (z2FreeEnergyAllBeta_self_duality hβ).1
  have hSinhPos : 0 < Real.sinh (2 * β) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(2 * β) < 2 * β by linarith)]
  have hCoshSq : Real.cosh (dualBeta β) ^ 2 * Real.sinh (2 * β) = Real.exp (2 * β) / 2 := by
    have h1 : Real.cosh (dualBeta β) ^ 2 * (1 - Real.tanh (dualBeta β) ^ 2) = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hc : Real.cosh (dualBeta β) ≠ 0 := (Real.cosh_pos _).ne'
      have hcs := Real.cosh_sq_sub_sinh_sq (dualBeta β)
      field_simp [hc]; linarith
    rw [tanh_dualBeta hβ] at h1
    have hS : Real.sinh (2 * β) = (Real.exp (2 * β) / 2) * (1 - Real.exp (-2 * β) ^ 2) := by
      rw [Real.sinh_eq]
      have hprod : Real.exp (2 * β) * Real.exp (-2 * β) ^ 2 = Real.exp (-(2 * β)) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    rw [hS]
    calc Real.cosh (dualBeta β) ^ 2 * (Real.exp (2 * β) / 2 * (1 - Real.exp (-2 * β) ^ 2))
        = (Real.cosh (dualBeta β) ^ 2 * (1 - Real.exp (-2 * β) ^ 2)) * (Real.exp (2 * β) / 2) := by ring
      _ = Real.exp (2 * β) / 2 := by rw [h1, one_mul]
  have hLogId : 6 * Real.log (Real.cosh (dualBeta β)) + 3 * Real.log (Real.sinh (2 * β)) =
      6 * β - 3 * Real.log 2 := by
    have hL := congrArg Real.log hCoshSq
    rw [Real.log_mul (pow_pos (Real.cosh_pos _) 2).ne' hSinhPos.ne', Real.log_pow,
      Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hL
    norm_num at hL; linarith
  have hSub : z2FreeEnergyAllBeta β - (6 * β - 3 * Real.log 2) =
      z2FreeEnergyAllBeta (dualBeta β) - 6 * Real.log (Real.cosh (dualBeta β)) := by linarith
  rwa [hSub]

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
