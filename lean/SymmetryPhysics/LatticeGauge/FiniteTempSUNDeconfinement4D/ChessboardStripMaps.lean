/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SiteReflectionPositivity

/-!
# Alternating Torus Strip Maps and Unit-Cube Support Preservation

Provides the discrete torus strip-reflection algebra on `S¹_{N_τ} × (ZMod (2 * M))³` used by the
heterogeneous 1D and 3D chessboard inequalities (`Chessboard1D.lean`, `Chessboard3D.lean`):
1. `linkInUnitStrip`, `linkInUnitCube`: observables localized in a unit slab `[0, 1]` or cube `[0, 1]³`.
2. `torusStripMap`, `torusStripReflect0`, `tileMap3`: alternating strip and tile maps, periodicity,
   reflection-translation commutation, and pairwise commutativity across distinct axes.
3. `unitStrip_preserved_under_stripMap`, `unitStrip_preserved_under_reflect0`,
   `unitStrip_preserved_other_axis`: support preservation under strip and cross-axis maps.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Real

noncomputable section

/-- Links lying in the unit strip `[0, 1]` along axis `a` of `(ZMod (2 * M))³`. -/
def linkInUnitStrip {Nτ M : ℕ} (a : Fin 3) : TorusLink Nτ (2 * M) → Prop
  | .time _ x => (x a).val = 0 ∨ (x a).val = 1
  | .space _ x i => if i = a then (x a).val = 0 else (x a).val = 0 ∨ (x a).val = 1

/-- Links lying in the unit 3-cube `[0, 1]³` of `(ZMod (2 * M))³`. -/
def linkInUnitCube {Nτ M : ℕ} (e : TorusLink Nτ (2 * M)) : Prop :=
  ∀ a : Fin 3, linkInUnitStrip a e

/-- Alternating 1D strip map moving the unit strip `[0, 1]` onto `[r, r + 1]` along axis `a`. -/
def torusStripMap {Nτ L N : ℕ} (a : Fin 3) (r : ℕ) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N :=
  if r % 2 = 0 then shiftTorusConfig a (r : ZMod L)
  else (shiftTorusConfig a ((r + 1 : ℕ) : ZMod L)).trans (siteReflectConfig a)

/-- Reflection of the unit strip `[0, 1]` onto itself along axis `a`. -/
def torusStripReflect0 {Nτ L N : ℕ} (a : Fin 3) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N :=
  (shiftTorusConfig a (1 : ZMod L)).trans (siteReflectConfig a)

/-- 3D alternating tile map moving `[0, 1]³` onto `[r₀, r₀+1] × [r₁, r₁+1] × [r₂, r₂+1]`. -/
def tileMap3 {Nτ M N : ℕ} (c : TorusSite (2 * M)) :
    SUNTorusConfig Nτ (2 * M) N ≃ᵐ SUNTorusConfig Nτ (2 * M) N :=
  ((torusStripMap 2 (c 2).val).trans (torusStripMap 1 (c 1).val)).trans (torusStripMap 0 (c 0).val)

lemma torusStripMap_even {Nτ L N : ℕ} (a : Fin 3) {r : ℕ} (hr : r % 2 = 0)
    (U : SUNTorusConfig Nτ L N) :
    torusStripMap a r U = shiftTorusConfig a (r : ZMod L) U := by
  simp [torusStripMap, hr]

lemma torusStripMap_odd {Nτ L N : ℕ} (a : Fin 3) {r : ℕ} (hr : r % 2 ≠ 0)
    (U : SUNTorusConfig Nτ L N) :
    torusStripMap a r U = siteReflectConfig a (shiftTorusConfig a ((r + 1 : ℕ) : ZMod L) U) := by
  simp [torusStripMap, hr]

lemma torusStripReflect0_apply {Nτ L N : ℕ} (a : Fin 3) (U : SUNTorusConfig Nτ L N) :
    torusStripReflect0 a U = siteReflectConfig a (shiftTorusConfig a (1 : ZMod L) U) := rfl

lemma torusStripMap_mod {Nτ M N : ℕ} (hM : 1 ≤ M) (a : Fin 3) (r : ℕ)
    (U : SUNTorusConfig Nτ (2 * M) N) :
    torusStripMap a (r % (2 * M)) U = torusStripMap a r U := by
  have hpar : (r % (2 * M)) % 2 = r % 2 := Nat.mod_mod_of_dvd r ⟨M, rfl⟩
  have hcast : ((r % (2 * M) : ℕ) : ZMod (2 * M)) = (r : ZMod (2 * M)) := by
    have : NeZero (2 * M) := ⟨by omega⟩
    rw [ZMod.natCast_mod]
  by_cases hr : r % 2 = 0
  · rw [torusStripMap_even a (hpar.trans hr), torusStripMap_even a hr, hcast]
  · rw [torusStripMap_odd a (by omega), torusStripMap_odd a hr, Nat.cast_add, Nat.cast_add, hcast]

lemma torusStripMap_siteReflect {Nτ M N : ℕ} (_hM : 1 ≤ M) (a : Fin 3) {i : ℕ} (hi : i < 2 * M)
    (U : SUNTorusConfig Nτ (2 * M) N) :
    torusStripMap a i (siteReflectConfig a U) = torusStripMap a (2 * M - 1 - i) U := by
  have h2M : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
  by_cases hp : i % 2 = 0
  · have hp' : (2 * M - 1 - i) % 2 ≠ 0 := by omega
    rw [torusStripMap_even a hp, torusStripMap_odd a hp', shiftTorusConfig_siteReflect]
    have hsum : (2 * M - 1 - i) + 1 + i = 2 * M := by omega
    have hZ : (((2 * M - 1 - i) + 1 : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M)) = 0 := by
      rw [← Nat.cast_add, hsum, h2M]
    have hneg : -(i : ZMod (2 * M)) = (((2 * M - 1 - i) + 1 : ℕ) : ZMod (2 * M)) :=
      (eq_neg_of_add_eq_zero_right (by rwa [add_comm] at hZ)).symm
    rw [hneg]
  · have hp' : (2 * M - 1 - i) % 2 = 0 := by omega
    rw [torusStripMap_odd a hp, torusStripMap_even a hp', shiftTorusConfig_siteReflect, siteReflectConfig_invol]
    have hsum : (2 * M - 1 - i) + (i + 1) = 2 * M := by omega
    have hZ : ((2 * M - 1 - i : ℕ) : ZMod (2 * M)) + ((i + 1 : ℕ) : ZMod (2 * M)) = 0 := by
      rw [← Nat.cast_add, hsum, h2M]
    have hneg : -((i + 1 : ℕ) : ZMod (2 * M)) = ((2 * M - 1 - i : ℕ) : ZMod (2 * M)) :=
      (eq_neg_of_add_eq_zero_right (by rwa [add_comm] at hZ)).symm
    rw [hneg]

lemma torusStripMap_shift_even {Nτ L N : ℕ} (a : Fin 3) {k : ℕ} (hk : k % 2 = 0) (j : ℕ)
    (U : SUNTorusConfig Nτ L N) :
    torusStripMap a j (shiftTorusConfig a (k : ZMod L) U) = torusStripMap a (k + j) U := by
  by_cases hj : j % 2 = 0
  · rw [torusStripMap_even a hj, torusStripMap_even a (by omega), shiftTorusConfig_add, Nat.cast_add, add_comm]
  · rw [torusStripMap_odd a hj, torusStripMap_odd a (by omega), shiftTorusConfig_add]
    have hEq : ((j + 1 : ℕ) : ZMod L) + (k : ZMod L) = ((k + j + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [hEq]

lemma torusStripReflect0_stripMap_shift_odd {Nτ L N : ℕ} (a : Fin 3) {k : ℕ} (hk : k % 2 = 1) (j : ℕ)
    (U : SUNTorusConfig Nτ L N) :
    torusStripReflect0 a (torusStripMap a j (shiftTorusConfig a (k : ZMod L) U)) =
      torusStripMap a (k + j) U := by
  rw [torusStripReflect0_apply]
  by_cases hj : j % 2 = 0
  · rw [torusStripMap_even a hj, torusStripMap_odd a (by omega), shiftTorusConfig_add, shiftTorusConfig_add]
    have hEq : (1 : ZMod L) + (j : ZMod L) + (k : ZMod L) = ((k + j + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [hEq]
  · rw [torusStripMap_odd a hj, torusStripMap_even a (by omega), shiftTorusConfig_siteReflect,
      siteReflectConfig_invol, shiftTorusConfig_add, shiftTorusConfig_add]
    have hEq : -(1 : ZMod L) + ((j + 1 : ℕ) : ZMod L) + (k : ZMod L) = ((k + j : ℕ) : ZMod L) := by
      push_cast; ring
    rw [hEq]

lemma shiftTorusConfig_comm_ne {Nτ L N : ℕ} {a b : Fin 3} (hab : a ≠ b) (ka kb : ZMod L)
    (U : SUNTorusConfig Nτ L N) :
    shiftTorusConfig a ka (shiftTorusConfig b kb U) = shiftTorusConfig b kb (shiftTorusConfig a ka U) := by
  have hS : ∀ x : TorusSite L, shiftSite1 b kb (shiftSite1 a ka x) = shiftSite1 a ka (shiftSite1 b kb x) := fun x => by
    funext i; unfold shiftSite1
    by_cases hia : i = a <;> by_cases hib : i = b
    · subst hia; exact (hab hib).elim
    · subst hia; simp [hib]
    · subst hib; simp [hia]
    · simp [hia, hib]
  funext e; cases e <;> simp [shiftTorusConfig, shiftLink1, hS]

lemma siteReflectConfig_shift_comm_ne {Nτ L N : ℕ} {a b : Fin 3} (hab : a ≠ b) (kb : ZMod L)
    (U : SUNTorusConfig Nτ L N) :
    siteReflectConfig a (shiftTorusConfig b kb U) = shiftTorusConfig b kb (siteReflectConfig a U) := by
  have hS : ∀ x : TorusSite L, shiftSite1 b kb (reflectSite1 a x) = reflectSite1 a (shiftSite1 b kb x) := fun x => by
    funext i; unfold shiftSite1 reflectSite1
    by_cases hia : i = a <;> by_cases hib : i = b
    · subst hia; exact (hab hib).elim
    · subst hia; simp [hib]
    · subst hib; simp [hia]
    · simp [hia, hib]
  funext e; cases e with
  | time t x => simp [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, hS]
  | space t x i =>
    by_cases hia : i = a
    · subst hia; simp [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, shiftSite1_stepTorus, hS]
    · simp [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, hia, hS]

lemma siteReflectConfig_comm_ne {Nτ L N : ℕ} {a b : Fin 3} (hab : a ≠ b)
    (U : SUNTorusConfig Nτ L N) :
    siteReflectConfig a (siteReflectConfig b U) = siteReflectConfig b (siteReflectConfig a U) := by
  have hS : ∀ x : TorusSite L, reflectSite1 b (reflectSite1 a x) = reflectSite1 a (reflectSite1 b x) := fun x => by
    funext i; unfold reflectSite1
    by_cases hia : i = a <;> by_cases hib : i = b
    · subst hia; exact (hab hib).elim
    · subst hia; simp [hib]
    · subst hib; simp [hia]
    · simp [hia, hib]
  funext e; cases e with
  | time t x => simp [siteReflectConfig_apply, hS]
  | space t x i =>
    by_cases hia : i = a <;> by_cases hib : i = b
    · subst hia; exact (hab hib).elim
    · subst hia
      simp [siteReflectConfig_apply, hib, reflectSite1_step_ne b hab, hS]
    · subst hib
      simp only [siteReflectConfig_apply, hia, ↓reduceIte]
      rw [← reflectSite1_step_ne a hab.symm, hS]
    · simp [siteReflectConfig_apply, hia, hib, hS]

lemma torusStripMap_comm_ne {Nτ L N : ℕ} {a b : Fin 3} (hab : a ≠ b) (ra rb : ℕ)
    (U : SUNTorusConfig Nτ L N) :
    torusStripMap a ra (torusStripMap b rb U) = torusStripMap b rb (torusStripMap a ra U) := by
  by_cases ha : ra % 2 = 0 <;> by_cases hb : rb % 2 = 0
  · rw [torusStripMap_even a ha, torusStripMap_even b hb, torusStripMap_even b hb, torusStripMap_even a ha,
      shiftTorusConfig_comm_ne hab]
  · rw [torusStripMap_even a ha, torusStripMap_odd b hb, torusStripMap_odd b hb, torusStripMap_even a ha,
      ← siteReflectConfig_shift_comm_ne hab.symm, shiftTorusConfig_comm_ne hab]
  · rw [torusStripMap_odd a ha, torusStripMap_even b hb, torusStripMap_even b hb, torusStripMap_odd a ha,
      shiftTorusConfig_comm_ne hab, siteReflectConfig_shift_comm_ne hab]
  · rw [torusStripMap_odd a ha, torusStripMap_odd b hb, torusStripMap_odd b hb, torusStripMap_odd a ha,
      ← siteReflectConfig_shift_comm_ne hab.symm, shiftTorusConfig_comm_ne hab,
      siteReflectConfig_comm_ne hab, ← siteReflectConfig_shift_comm_ne hab]

lemma unitStrip_preserved_under_stripMap {Nτ M N : ℕ} (hM : 1 ≤ M) (a : Fin 3) {j : ℕ} (hj : j < M)
    {U V : SUNTorusConfig Nτ (2 * M) N}
    (hUV : ∀ e, linkInClosedPosHalf a e → U e = V e) :
    ∀ e, linkInUnitStrip a e → torusStripMap a j U e = torusStripMap a j V e := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hval : ∀ n : ℕ, n < 2 * M → ((n : ZMod (2 * M))).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have hsub : ∀ (u : ZMod (2 * M)) (m : ℕ), u.val ≤ 1 → m ≤ M →
      (u.val = 0 → (-u + (m : ZMod (2 * M))).val = m) ∧
      (u.val = 1 → 1 ≤ m → (-u + (m : ZMod (2 * M))).val = m - 1) := fun u m hu hm => by
    constructor
    · intro h0
      have hu0 : u = 0 := by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero]
      rw [hu0, neg_zero, zero_add]; exact hval m (by omega)
    · intro h1 hm1
      have hu1 : u = 1 := by rw [← ZMod.natCast_zmod_val u, h1, Nat.cast_one]
      have hEq : (-u + (m : ZMod (2 * M))) = ((m - 1 : ℕ) : ZMod (2 * M)) := by
        have hm1' : ((m - 1 : ℕ) : ZMod (2 * M)) + 1 = (m : ZMod (2 * M)) := by
          have := congrArg (fun k : ℕ => (k : ZMod (2 * M))) (Nat.sub_add_cancel hm1)
          simpa using this
        rw [hu1, ← hm1']; ring
      rw [hEq]; exact hval (m - 1) (by omega)
  intro e he
  by_cases hp : j % 2 = 0
  · rw [torusStripMap_even a hp, torusStripMap_even a hp]
    cases e with
    | time t x =>
      apply hUV (.time t (shiftSite1 a (j : ZMod (2 * M)) x))
      simp only [linkInUnitStrip] at he
      simp only [linkInClosedPosHalf, shiftSite1, Function.update_self]
      rcases he with h0 | h1
      · have hx : x a = 0 := by rw [← ZMod.natCast_zmod_val (x a), h0, Nat.cast_zero]
        rw [hx, zero_add, hval j (by omega)]; omega
      · have hx : x a = 1 := by rw [← ZMod.natCast_zmod_val (x a), h1, Nat.cast_one]
        rw [hx, show (1 : ZMod (2 * M)) + (j : ZMod (2 * M)) = ((j + 1 : ℕ) : ZMod (2 * M)) by push_cast; ring,
          hval (j + 1) (by omega)]; omega
    | space t x i =>
      apply hUV (.space t (shiftSite1 a (j : ZMod (2 * M)) x) i)
      by_cases hi : i = a
      · subst hi; simp only [linkInUnitStrip, ↓reduceIte] at he
        simp only [linkInClosedPosHalf, ↓reduceIte, shiftSite1, Function.update_self]
        have hx : x i = 0 := by rw [← ZMod.natCast_zmod_val (x i), he, Nat.cast_zero]
        rw [hx, zero_add, hval j (by omega)]; omega
      · simp only [linkInUnitStrip, hi, ↓reduceIte] at he
        simp only [linkInClosedPosHalf, hi, ↓reduceIte, shiftSite1, Function.update_self]
        rcases he with h0 | h1
        · have hx : x a = 0 := by rw [← ZMod.natCast_zmod_val (x a), h0, Nat.cast_zero]
          rw [hx, zero_add, hval j (by omega)]; omega
        · have hx : x a = 1 := by rw [← ZMod.natCast_zmod_val (x a), h1, Nat.cast_one]
          rw [hx, show (1 : ZMod (2 * M)) + (j : ZMod (2 * M)) = ((j + 1 : ℕ) : ZMod (2 * M)) by push_cast; ring,
            hval (j + 1) (by omega)]; omega
  · rw [torusStripMap_odd a hp, torusStripMap_odd a hp]
    cases e with
    | time t x =>
      simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      apply hUV (.time t (shiftSite1 a ((j + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 a x)))
      simp only [linkInUnitStrip] at he
      simp only [linkInClosedPosHalf, shiftSite1, reflectSite1, Function.update_self]
      rcases he with h0 | h1
      · rw [(hsub (x a) (j + 1) (by omega) (by omega)).1 h0]; omega
      · rw [(hsub (x a) (j + 1) (by omega) (by omega)).2 h1 (by omega)]; omega
    | space t x i =>
      by_cases hi : i = a
      · subst hi
        simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, ↓reduceIte]
        congr 1
        apply hUV (.space t (shiftSite1 i ((j + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 i (stepTorus x i))) i)
        simp only [linkInUnitStrip, ↓reduceIte] at he
        simp only [linkInClosedPosHalf, ↓reduceIte, shiftSite1, reflectSite1, stepTorus, Function.update_self]
        have hx : x i = 0 := by rw [← ZMod.natCast_zmod_val (x i), he, Nat.cast_zero]
        have hstep1 : (x i + 1).val = 1 := by rw [hx, zero_add]; simpa using hval 1 (by omega)
        rw [(hsub (x i + 1) (j + 1) (by omega) (by omega)).2 hstep1 (by omega)]; omega
      · simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, hi, ↓reduceIte]
        apply hUV (.space t (shiftSite1 a ((j + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 a x)) i)
        simp only [linkInUnitStrip, hi, ↓reduceIte] at he
        simp only [linkInClosedPosHalf, hi, ↓reduceIte, shiftSite1, reflectSite1, Function.update_self]
        rcases he with h0 | h1
        · rw [(hsub (x a) (j + 1) (by omega) (by omega)).1 h0]; omega
        · rw [(hsub (x a) (j + 1) (by omega) (by omega)).2 h1 (by omega)]; omega

lemma unitStrip_preserved_under_reflect0 {Nτ M N : ℕ} (hM : 1 ≤ M) (a : Fin 3)
    {U V : SUNTorusConfig Nτ (2 * M) N}
    (hUV : ∀ e, linkInUnitStrip a e → U e = V e) :
    ∀ e, linkInUnitStrip a e → torusStripReflect0 a U e = torusStripReflect0 a V e := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hval : ∀ n : ℕ, n < 2 * M → ((n : ZMod (2 * M))).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have hflip : ∀ u : ZMod (2 * M), u.val = 0 ∨ u.val = 1 → (-u + 1).val = 0 ∨ (-u + 1).val = 1 := fun u hu => by
    rcases hu with h0 | h1
    · have hu0 : u = 0 := by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero]
      right; rw [hu0, neg_zero, zero_add]; simpa using hval 1 (by omega)
    · have hu1 : u = 1 := by rw [← ZMod.natCast_zmod_val u, h1, Nat.cast_one]
      left; rw [hu1, neg_add_cancel, ZMod.val_zero]
  intro e he
  rw [torusStripReflect0_apply, torusStripReflect0_apply]
  cases e with
  | time t x =>
    simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    apply hUV (.time t (shiftSite1 a 1 (reflectSite1 a x)))
    simp only [linkInUnitStrip, shiftSite1, reflectSite1, Function.update_self] at he ⊢
    exact hflip (x a) he
  | space t x i =>
    by_cases hi : i = a
    · subst hi
      simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, ↓reduceIte]
      congr 1; apply hUV (.space t (shiftSite1 i 1 (reflectSite1 i (stepTorus x i))) i)
      simp only [linkInUnitStrip, ↓reduceIte, shiftSite1, reflectSite1, stepTorus, Function.update_self] at he ⊢
      have hx : x i = 0 := by rw [← ZMod.natCast_zmod_val (x i), he, Nat.cast_zero]
      rw [hx, zero_add, neg_add_cancel, ZMod.val_zero]
    · simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, hi, ↓reduceIte]
      apply hUV (.space t (shiftSite1 a 1 (reflectSite1 a x)) i)
      simp only [linkInUnitStrip, hi, ↓reduceIte, shiftSite1, reflectSite1, Function.update_self] at he ⊢
      exact hflip (x a) he

lemma unitStrip_preserved_other_axis {Nτ M N : ℕ} {a b : Fin 3} (hab : a ≠ b) (r : ℕ)
    {U V : SUNTorusConfig Nτ (2 * M) N}
    (hUV : ∀ e, linkInUnitStrip a e → U e = V e) :
    ∀ e, linkInUnitStrip a e → torusStripMap b r U e = torusStripMap b r V e := fun e he => by
  by_cases hp : r % 2 = 0
  · rw [torusStripMap_even b hp, torusStripMap_even b hp]
    cases e with
    | time t x =>
      apply hUV (.time t (shiftSite1 b (r : ZMod (2 * M)) x))
      simpa [linkInUnitStrip, shiftSite1, hab] using he
    | space t x i =>
      apply hUV (.space t (shiftSite1 b (r : ZMod (2 * M)) x) i)
      by_cases hi : i = a <;> simpa [linkInUnitStrip, hi, shiftSite1, hab] using he
  · rw [torusStripMap_odd b hp, torusStripMap_odd b hp]
    cases e with
    | time t x =>
      simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      apply hUV (.time t (shiftSite1 b ((r + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 b x)))
      simpa [linkInUnitStrip, shiftSite1, reflectSite1, hab] using he
    | space t x i =>
      by_cases hib : i = b
      · subst hib
        simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, ↓reduceIte]
        congr 1; apply hUV (.space t (shiftSite1 i ((r + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 i (stepTorus x i))) i)
        simpa [linkInUnitStrip, hab.symm, shiftSite1, reflectSite1, stepTorus, hab] using he
      · simp only [siteReflectConfig_apply, shiftTorusConfig, shiftLink1, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, hib, ↓reduceIte]
        apply hUV (.space t (shiftSite1 b ((r + 1 : ℕ) : ZMod (2 * M)) (reflectSite1 b x)) i)
        by_cases hia : i = a <;> simpa [linkInUnitStrip, hia, shiftSite1, reflectSite1, hab] using he

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
