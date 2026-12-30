/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNSplitEquiv

/-!
# Exact Temporal-Gauge Factorization at `β_s = 0` on `S¹_{N_τ} × (ZMod L)³`

Integrates out spatial links and intermediate temporal slices using `LargeBetaSUNSplitEquiv.lean`
to express `β_s = 0` torus integrals of Polyakov-holonomy observables directly in terms of
`bondKernel Nτ N βt`:
`∫ U, sunTorusAnisoWeight N βt 0 U * f (W U) dU =
 ∫ W, (∏ x, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) * f W dW`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

private lemma group_temp_gauge_step {G : Type*} [Group G] (gx gy ux uy vk vk1 : G) :
    ux * ((gx * ux)⁻¹ * vk1 * (gy * uy)) * uy⁻¹ * (gx⁻¹ * vk * gy)⁻¹ =
      gx⁻¹ * (vk1 * vk⁻¹) * (gx⁻¹)⁻¹ := by group

private lemma group_temp_gauge_close {G : Type*} [Group G] (gx gy ux uy v0 vn : G) :
    ux * v0 * uy⁻¹ * (gx⁻¹ * vn * gy)⁻¹ =
      gx⁻¹ * ((gx * ux) * v0 * (gy * uy)⁻¹ * vn⁻¹) * (gx⁻¹)⁻¹ := by group

private lemma prodPath_last {N n : ℕ} (hn : 0 < n) (f : Fin n → CompactSU N) :
    prodPath f = prodPath (fun j : Fin (n - 1) => f ⟨j.1, by omega⟩) * f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    have h := prodPath_snoc' m (fun j => if hj : j < m + 1 then f ⟨j, hj⟩ else 1)
    have hL : prodPath f = prodPath (fun j : Fin (m + 1) => if hj : j.1 < m + 1 then f ⟨j.1, hj⟩ else 1) :=
      prodPath_congr fun j => by simp [j.isLt]
    rw [hL, h, dif_pos (Nat.lt_succ_self m)]
    congr 1; exact prodPath_congr fun j => by simp [Nat.lt_succ_of_lt j.isLt]

private def tempPrefixProd {Nτ L N : ℕ} (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N)
    (m : ℕ) (hm : m ≤ Nτ - 1) (x : TorusSite L) : CompactSU N :=
  prodPath (fun j : Fin m => Ui (x, ⟨j.1, by omega⟩))

private lemma sunTorusAnisoWeight_betaS0_eq {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (βt : ℝ) (U : SUNTorusConfig Nτ L N) :
    sunTorusAnisoWeight N βt 0 U =
      ∏ x : TorusSite L, ∏ i : Fin 3, ∏ k : Fin Nτ,
        linkWeight N βt (sunTorusPlaqHol U (.temp (k.1 : ZMod Nτ) x i)) := by
  unfold sunTorusAnisoWeight
  have hPart : (∏ p : TorusPlaq Nτ L, linkWeight N (torusPlaqBeta βt 0 p) (sunTorusPlaqHol U p)) =
      (∏ t : ZMod Nτ, ∏ x : TorusSite L, ∏ i : Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp t x i))) *
      (∏ t : ZMod Nτ, ∏ x : TorusSite L, ∏ pl : SpatialPlane, linkWeight N 0 (sunTorusPlaqHol U (.space t x pl))) := by
    let eP : TorusPlaq Nτ L ≃ (ZMod Nτ × TorusSite L × Fin 3) ⊕ (ZMod Nτ × TorusSite L × SpatialPlane) :=
      { toFun := fun p => match p with
          | .temp t x i => Sum.inl (t, x, i)
          | .space t x pl => Sum.inr (t, x, pl)
        invFun := fun s => match s with
          | Sum.inl (t, x, i) => .temp t x i
          | Sum.inr (t, x, pl) => .space t x pl
        left_inv := fun p => by cases p <;> rfl
        right_inv := fun s => by rcases s with ⟨t, x, i⟩ | ⟨t, x, pl⟩ <;> rfl }
    rw [Fintype.prod_equiv eP _ (fun s => match s with
      | Sum.inl (t, x, i) => linkWeight N βt (sunTorusPlaqHol U (.temp t x i))
      | Sum.inr (t, x, pl) => linkWeight N 0 (sunTorusPlaqHol U (.space t x pl)))
      (fun p => by cases p <;> rfl), Fintype.prod_sum_type]
    simp only [Fintype.prod_prod_type]
  rw [hPart]
  have hSp1 : (∏ t : ZMod Nτ, ∏ x : TorusSite L, ∏ pl : SpatialPlane,
      linkWeight N 0 (sunTorusPlaqHol U (.space t x pl))) = 1 :=
    Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by simp [linkWeight]
  rw [hSp1, mul_one, Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  let eT : ZMod Nτ ≃ Fin Nτ :=
    { toFun := fun t => ⟨t.val, ZMod.val_lt t⟩
      invFun := fun k => (k.1 : ZMod Nτ)
      left_inv := fun t => ZMod.natCast_zmod_val t
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  exact Fintype.prod_equiv eT _ _ fun t => by simp [eT]

private lemma split3_symm_time {Nτ L N : ℕ} [NeZero Nτ]
    (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
    (Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N) (t : ZMod Nτ) (x : TorusSite L) :
    (torusConfigSplit3MEquiv Nτ L N).symm ((Ui, Ul), Us) (.time t x) =
      if h : t.val < Nτ - 1 then Ui (x, ⟨t.val, h⟩) else Ul x := rfl

private lemma split3_symm_space {Nτ L N : ℕ} [NeZero Nτ]
    (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
    (Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N) (t : ZMod Nτ) (x : TorusSite L) (i : Fin 3) :
    (torusConfigSplit3MEquiv Nτ L N).symm ((Ui, Ul), Us) (.space t x i) =
      Us (x, i) ⟨t.val, ZMod.val_lt t⟩ := rfl

private lemma shiftSpaceMEquiv_apply {Nτ L N : ℕ}
    (g : TorusSite L → Fin Nτ → CompactSU N)
    (V : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N) (xi : TorusSite L × Fin 3) (k : Fin Nτ) :
    shiftSpaceMEquiv g V xi k = (g xi.1 k)⁻¹ * V xi k * g (stepTorus xi.1 xi.2) k := rfl

private lemma tempPlaqHol_shiftS_step {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
    (V : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N)
    (x : TorusSite L) (i : Fin 3) (k : Fin (Nτ - 1)) :
    sunTorusPlaqHol ((torusConfigSplit3MEquiv Nτ L N).symm
        ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V))
      (.temp (k.1 : ZMod Nτ) x i) =
    (tempPrefixProd Ui k.1 (by omega) x)⁻¹ *
      (V (x, i) ⟨k.1 + 1, by omega⟩ * (V (x, i) ⟨k.1, by omega⟩)⁻¹) *
      ((tempPrefixProd Ui k.1 (by omega) x)⁻¹)⁻¹ := by
  have hkLt : k.1 < Nτ := by omega
  have hk1Lt : k.1 + 1 < Nτ := by omega
  have ht0 : ((k.1 : ZMod Nτ)).val = k.1 := ZMod.val_natCast_of_lt hkLt
  have ht1 : ((k.1 : ZMod Nτ) + 1).val = k.1 + 1 := by
    rw [show ((k.1 : ZMod Nτ) + 1) = ((k.1 + 1 : ℕ) : ZMod Nτ) by push_cast; rfl,
      ZMod.val_natCast_of_lt hk1Lt]
  have hGsucc : ∀ z : TorusSite L,
      tempPrefixProd Ui (k.1 + 1) (by omega) z = tempPrefixProd Ui k.1 (by omega) z * Ui (z, k) := fun z => by
    let fz : ℕ → CompactSU N := fun j => if h : j < Nτ - 1 then Ui (z, ⟨j, h⟩) else 1
    have h1 : tempPrefixProd Ui (k.1 + 1) (by omega) z = prodPath (fun j : Fin (k.1 + 1) => fz j.1) :=
      prodPath_congr fun j => by dsimp only [fz]; rw [dif_pos (by omega)]
    have h2 : tempPrefixProd Ui k.1 (by omega) z = prodPath (fun j : Fin k.1 => fz j.1) :=
      prodPath_congr fun j => by dsimp only [fz]; rw [dif_pos (by omega)]
    rw [h1, h2, prodPath_snoc' k.1 fz]; dsimp only [fz]; rw [dif_pos k.isLt]
  have hTime : ∀ z : TorusSite L,
      (torusConfigSplit3MEquiv Nτ L N).symm
        ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
        (.time (k.1 : ZMod Nτ) z) = Ui (z, k) := fun z => by
    rw [split3_symm_time, dif_pos (by rw [ht0]; exact k.isLt)]
    congr 1; exact Prod.ext rfl (Fin.ext ht0)
  have hSp0 : (torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
      (.space (k.1 : ZMod Nτ) x i) =
      (tempPrefixProd Ui k.1 (by omega) x)⁻¹ * V (x, i) ⟨k.1, hkLt⟩ *
        tempPrefixProd Ui k.1 (by omega) (stepTorus x i) := by
    rw [split3_symm_space, shiftSpaceMEquiv_apply]
    have hFin : (⟨((k.1 : ZMod Nτ)).val, ZMod.val_lt _⟩ : Fin Nτ) = ⟨k.1, hkLt⟩ := Fin.ext ht0
    rw [hFin]
  have hSp1 : (torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
      (.space ((k.1 : ZMod Nτ) + 1) x i) =
      (tempPrefixProd Ui (k.1 + 1) (by omega) x)⁻¹ * V (x, i) ⟨k.1 + 1, hk1Lt⟩ *
        tempPrefixProd Ui (k.1 + 1) (by omega) (stepTorus x i) := by
    rw [split3_symm_space, shiftSpaceMEquiv_apply]
    have hFin : (⟨((k.1 : ZMod Nτ) + 1).val, ZMod.val_lt _⟩ : Fin Nτ) = ⟨k.1 + 1, hk1Lt⟩ := Fin.ext ht1
    rw [hFin]
  dsimp only [sunTorusPlaqHol]
  rw [hTime x, hTime (stepTorus x i), hSp0, hSp1, hGsucc x, hGsucc (stepTorus x i)]
  exact group_temp_gauge_step _ _ _ _ _ _

private lemma tempPlaqHol_shiftS_close {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
    (V : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N)
    (x : TorusSite L) (i : Fin 3) :
    sunTorusPlaqHol ((torusConfigSplit3MEquiv Nτ L N).symm
        ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V))
      (.temp ((Nτ - 1 : ℕ) : ZMod Nτ) x i) =
    (tempPrefixProd Ui (Nτ - 1) le_rfl x)⁻¹ *
      ((tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x) * V (x, i) ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩ *
        (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus x i) * Ul (stepTorus x i))⁻¹ *
        (V (x, i) ⟨Nτ - 1, by have := Nat.pos_of_ne_zero (NeZero.ne Nτ); omega⟩)⁻¹) *
      ((tempPrefixProd Ui (Nτ - 1) le_rfl x)⁻¹)⁻¹ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hltLast : Nτ - 1 < Nτ := by omega
  have htL : (((Nτ - 1 : ℕ) : ZMod Nτ)).val = Nτ - 1 := ZMod.val_natCast_of_lt hltLast
  have ht0 : (((Nτ - 1 : ℕ) : ZMod Nτ) + 1) = 0 := by
    rw [show (((Nτ - 1 : ℕ) : ZMod Nτ) + 1) = ((Nτ - 1 + 1 : ℕ) : ZMod Nτ) by push_cast; rfl,
      Nat.sub_add_cancel hNτ, ZMod.natCast_self]
  have hTimeL : ∀ z : TorusSite L,
      (torusConfigSplit3MEquiv Nτ L N).symm
        ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
        (.time ((Nτ - 1 : ℕ) : ZMod Nτ) z) = Ul z := fun z => by
    rw [split3_symm_time, dif_neg (by rw [htL]; exact lt_irrefl _)]
  have hSp0 : (torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
      (.space 0 x i) = V (x, i) ⟨0, hNτ⟩ := by
    rw [split3_symm_space, shiftSpaceMEquiv_apply]
    have hFin : (⟨(0 : ZMod Nτ).val, ZMod.val_lt _⟩ : Fin Nτ) = ⟨0, hNτ⟩ := Fin.ext ZMod.val_zero
    rw [hFin]
    have hG0 : ∀ z, tempPrefixProd Ui 0 (by omega) z = 1 := fun z => prodPath_zero _
    rw [hG0 x, hG0 (stepTorus x i), inv_one, one_mul, mul_one]
  have hSpL : (torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V)
      (.space ((Nτ - 1 : ℕ) : ZMod Nτ) x i) =
      (tempPrefixProd Ui (Nτ - 1) le_rfl x)⁻¹ * V (x, i) ⟨Nτ - 1, hltLast⟩ *
        tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus x i) := by
    rw [split3_symm_space, shiftSpaceMEquiv_apply]
    have hFin : (⟨(((Nτ - 1 : ℕ) : ZMod Nτ)).val, ZMod.val_lt _⟩ : Fin Nτ) = ⟨Nτ - 1, hltLast⟩ := Fin.ext htL
    rw [hFin]
  dsimp only [sunTorusPlaqHol]
  rw [ht0, hTimeL x, hTimeL (stepTorus x i), hSp0, hSpL]
  exact group_temp_gauge_close _ _ _ _ _ _

private lemma sunTorusAnisoWeight_betaS0_shiftS_eq {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt : ℝ)
    (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
    (V : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N) :
    sunTorusAnisoWeight N βt 0 ((torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (k : Fin Nτ) => tempPrefixProd Ui k.1 (by omega) z) V)) =
    ∏ xi : TorusSite L × Fin 3,
      ((∏ k : Fin (Nτ - 1), linkWeight N βt (V xi ⟨k.1 + 1, by omega⟩ * (V xi ⟨k.1, by omega⟩)⁻¹)) *
        linkWeight N βt ((tempPrefixProd Ui (Nτ - 1) le_rfl xi.1 * Ul xi.1) *
          V xi ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩ *
          (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus xi.1 xi.2) * Ul (stepTorus xi.1 xi.2))⁻¹ *
          (V xi ⟨Nτ - 1, by have := Nat.pos_of_ne_zero (NeZero.ne Nτ); omega⟩)⁻¹)) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  rw [sunTorusAnisoWeight_betaS0_eq, ← Fintype.prod_prod_type']
  refine Finset.prod_congr rfl fun ⟨x, i⟩ _ => ?_
  have hSplit : ∀ (n : ℕ) (hn : 0 < n) (g : Fin n → ℝ),
      (∏ k : Fin n, g k) = (∏ k : Fin (n - 1), g ⟨k.1, by omega⟩) * g ⟨n - 1, by omega⟩ := by
    intro n hn g; cases n with
    | zero => omega
    | succ r => rw [Fin.prod_univ_castSucc]; congr 1
  rw [hSplit Nτ hNτ (fun k => linkWeight N βt
    (sunTorusPlaqHol ((torusConfigSplit3MEquiv Nτ L N).symm
      ((Ui, Ul), shiftSpaceMEquiv (fun z (j : Fin Nτ) => tempPrefixProd Ui j.1 (by omega) z) V))
      (.temp (k.1 : ZMod Nτ) x i)))]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) ?_
  · rw [tempPlaqHol_shiftS_step Ui Ul V x i k, linkWeight_conj]
  · rw [tempPlaqHol_shiftS_close Ui Ul V x i, linkWeight_conj]

/-- **Exact Temporal-Gauge Factorization at `β_s = 0`:**
for any bounded measurable `f : (TorusSite L → CompactSU N) → ℝ` (with `f` integrable against the
site product Haar measure),
`∫ U, sunTorusAnisoWeight N βt 0 U * f (fun x => sunTorusPolyakovHol U x) ∂μSUNTorus =
 ∫ W, (∏ x, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) * f W ∂μSite`. -/
theorem integral_sunTorusAnisoWeight_betaS0 {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt : ℝ)
    {f : (TorusSite L → CompactSU N) → ℝ}
    (hfMeas : AEStronglyMeasurable f (μSite L N))
    (hfBdd : ∃ C : ℝ, ∀ W, |f W| ≤ C) :
    (∫ U : SUNTorusConfig Nτ L N,
      sunTorusAnisoWeight N βt 0 U * f (fun x => sunTorusPolyakovHol U x) ∂(μSUNTorus Nτ L N)) =
    ∫ W : TorusSite L → CompactSU N,
      (∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) * f W
      ∂(μSite L N) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let μI : Measure (TorusSite L × Fin (Nτ - 1) → CompactSU N) := Measure.pi fun _ => suNHaarMeasure N
  let μS : Measure ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) := Measure.pi fun _ => μFinSU Nτ N
  have hProbI : IsProbabilityMeasure μI := by unfold μI; infer_instance
  have hProbS : IsProbabilityMeasure μS := by unfold μS; infer_instance
  let split := torusConfigSplit3MEquiv Nτ L N
  rw [← (mp_torusConfigSplit3_symm Nτ L N).integral_comp' (g := fun U =>
    sunTorusAnisoWeight N βt 0 U * f (fun x => sunTorusPolyakovHol U x))]
  have hW_eq : ∀ (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N)
      (Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N) (x : TorusSite L),
      sunTorusPolyakovHol (split.symm ((Ui, Ul), Us)) x =
        tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x := fun Ui Ul Us x => by
    unfold sunTorusPolyakovHol tempPrefixProd
    rw [prodPath_last hNτ]
    have hFun : ∀ k : Fin Nτ,
        split.symm ((Ui, Ul), Us) (.time (k.1 : ZMod Nτ) x) =
          if h : k.1 < Nτ - 1 then Ui (x, ⟨k.1, h⟩) else Ul x := fun k => by
      change (if h : (k.1 : ZMod Nτ).val < Nτ - 1 then Ui (x, ⟨(k.1 : ZMod Nτ).val, h⟩) else Ul x) = _
      simp [ZMod.val_natCast_of_lt k.isLt]
    congr 1
    · exact prodPath_congr fun j => by rw [hFun ⟨j.1, by omega⟩, dif_pos j.isLt]
    · rw [hFun ⟨Nτ - 1, by omega⟩, dif_neg (lt_irrefl _)]
  obtain ⟨Cf, hCf⟩ := hfBdd
  have hJointInt : Integrable (fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
        ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
      sunTorusAnisoWeight N βt 0 (split.symm p) * f (fun x => sunTorusPolyakovHol (split.symm p) x))
      ((μI.prod (μSite L N)).prod μS) := by
    have hWtCont : Continuous (fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
        ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) => sunTorusAnisoWeight N βt 0 (split.symm p)) := by
      have hSymmCont : Continuous (split.symm : _ → SUNTorusConfig Nτ L N) := continuous_pi fun e => by
        cases e with
        | time t x =>
          change Continuous fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
              ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
            if h : t.val < Nτ - 1 then p.1.1 (x, ⟨t.val, h⟩) else p.1.2 x
          by_cases h : t.val < Nτ - 1
          · simp only [dif_pos h]; exact ((continuous_apply _).comp continuous_fst).comp continuous_fst
          · simp only [dif_neg h]; exact ((continuous_apply _).comp continuous_snd).comp continuous_fst
        | space t x i =>
          exact (continuous_apply (⟨t.val, ZMod.val_lt t⟩ : Fin Nτ)).comp
            ((continuous_apply (x, i)).comp continuous_snd)
      exact (continuous_sunTorusAnisoWeight N βt 0).comp hSymmCont
    have hWmeas : MeasurePreserving (fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
        ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) => fun x => sunTorusPolyakovHol (split.symm p) x)
        ((μI.prod (μSite L N)).prod μS) (μSite L N) := by
      have hMapEq : (fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
          ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) => fun x => sunTorusPolyakovHol (split.symm p) x) =
          fun p x => tempPrefixProd p.1.1 (Nτ - 1) le_rfl x * p.1.2 x :=
        funext fun ⟨⟨Ui, Ul⟩, Us⟩ => funext (hW_eq Ui Ul Us)
      rw [hMapEq]
      have hM : Measurable (fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
          ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
          fun x => tempPrefixProd p.1.1 (Nτ - 1) le_rfl x * p.1.2 x) :=
        measurable_pi_lambda _ fun x => (continuous_suN_mul
          (continuous_prodPath fun j : Fin (Nτ - 1) =>
            (continuous_apply (x, j)).comp (continuous_fst.comp continuous_fst))
          ((continuous_apply x).comp (continuous_snd.comp continuous_fst))).measurable
      refine ⟨hM, (Measure.pi_eq fun s hs => ?_).symm⟩
      rw [Measure.map_apply hM (MeasurableSet.univ_pi hs), Measure.prod_apply (hM (MeasurableSet.univ_pi hs))]
      have hSliceS : ∀ q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N),
          μS ((fun Us => (q, Us)) ⁻¹'
            ((fun p x => tempPrefixProd p.1.1 (Nτ - 1) le_rfl x * p.1.2 x) ⁻¹' Set.univ.pi s)) =
          ((fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
              fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) ⁻¹' Set.univ.pi s).indicator
            (fun _ => (1 : ENNReal)) q := fun q => by
        by_cases hq : q ∈ (fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
            fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) ⁻¹' Set.univ.pi s
        · rw [Set.indicator_of_mem hq]
          have : (fun Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N => (q, Us)) ⁻¹'
              ((fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
                ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
                fun x => tempPrefixProd p.1.1 (Nτ - 1) le_rfl x * p.1.2 x) ⁻¹' Set.univ.pi s) = Set.univ := by
            ext Us; exact iff_of_true hq trivial
          rw [this, hProbS.measure_univ]
        · rw [Set.indicator_of_notMem hq]
          have : (fun Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N => (q, Us)) ⁻¹'
              ((fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
                ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
                fun x => tempPrefixProd p.1.1 (Nτ - 1) le_rfl x * p.1.2 x) ⁻¹' Set.univ.pi s) = ∅ := by
            ext Us; exact iff_of_false hq id
          rw [this, measure_empty]
      simp_rw [hSliceS]
      have hM1 : Measurable (fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
          fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) :=
        measurable_pi_lambda _ fun x => (continuous_suN_mul
          (continuous_prodPath fun j : Fin (Nτ - 1) => (continuous_apply (x, j)).comp continuous_fst)
          ((continuous_apply x).comp continuous_snd)).measurable
      rw [lintegral_indicator (hM1 (MeasurableSet.univ_pi hs)), lintegral_const, one_mul,
        Measure.restrict_apply_univ, Measure.prod_apply (hM1 (MeasurableSet.univ_pi hs))]
      have hSliceL : ∀ Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N,
          μSite L N ((fun Ul => (Ui, Ul)) ⁻¹'
            ((fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
              fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) ⁻¹' Set.univ.pi s)) =
            ∏ x : TorusSite L, suNHaarMeasure N (s x) := fun Ui => by
        have hPreL : (fun Ul => (Ui, Ul)) ⁻¹'
            ((fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
              fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) ⁻¹' Set.univ.pi s) =
            (piCoordEquivSU fun x => mulLeftMEquivSU (tempPrefixProd Ui (Nτ - 1) le_rfl x)) ⁻¹' Set.univ.pi s := rfl
        dsimp only [μSite]
        rw [hPreL, (mp_piCoordEquivSU _ fun x => measurePreserving_mul_left (suNHaarMeasure N) _).measure_preimage
          (MeasurableSet.univ_pi hs).nullMeasurableSet, Measure.pi_pi]
      simp_rw [hSliceL, lintegral_const, hProbI.measure_univ, mul_one]
    have hfComp : AEStronglyMeasurable (fun p => f (fun x => sunTorusPolyakovHol (split.symm p) x))
        ((μI.prod (μSite L N)).prod μS) := hfMeas.comp_measurePreserving hWmeas
    obtain ⟨Mwt, hMwt⟩ := isCompact_univ.exists_bound_of_continuousOn hWtCont.continuousOn
    refine Integrable.mono' (integrable_const (max Mwt 0 * max Cf 0))
      (hWtCont.aestronglyMeasurable.mul hfComp) (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (f _)]
    exact mul_le_mul ((hMwt p (Set.mem_univ p)).trans (le_max_left _ _)) ((hCf _).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  rw [integral_prod _ hJointInt]
  have hInnerS : ∀ (Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N) (Ul : TorusSite L → CompactSU N),
      (∫ Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N,
        sunTorusAnisoWeight N βt 0 (split.symm ((Ui, Ul), Us)) *
          f (fun x => sunTorusPolyakovHol (split.symm ((Ui, Ul), Us)) x) ∂μS) =
      (∏ x : TorusSite L, ∏ i : Fin 3,
        bondKernel Nτ N βt (tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x)
          (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus x i) * Ul (stepTorus x i))) *
        f (fun x => tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x) := fun Ui Ul => by
    simp_rw [hW_eq Ui Ul]
    rw [integral_mul_const]
    congr 1
    let shiftS := shiftSpaceMEquiv (fun z (k : Fin Nτ) => tempPrefixProd Ui k.1 (by omega) z)
    have hmpS : MeasurePreserving shiftS μS μS :=
      mp_shiftSpaceMEquiv (fun z (k : Fin Nτ) => tempPrefixProd Ui k.1 (by omega) z)
    rw [← hmpS.integral_comp' (g := fun Us => sunTorusAnisoWeight N βt 0 (split.symm ((Ui, Ul), Us)))]
    dsimp only [split, shiftS]
    simp_rw [sunTorusAnisoWeight_betaS0_shiftS_eq βt Ui Ul]
    let factor (xi : TorusSite L × Fin 3) (v : Fin Nτ → CompactSU N) : ℝ :=
      (∏ k : Fin (Nτ - 1), linkWeight N βt (v ⟨k.1 + 1, by omega⟩ * (v ⟨k.1, by omega⟩)⁻¹)) *
        linkWeight N βt ((tempPrefixProd Ui (Nτ - 1) le_rfl xi.1 * Ul xi.1) *
          v ⟨0, hNτ⟩ *
          (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus xi.1 xi.2) * Ul (stepTorus xi.1 xi.2))⁻¹ *
          (v ⟨Nτ - 1, by omega⟩)⁻¹)
    dsimp only [μS]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (f := factor), Fintype.prod_prod_type]
    rfl
  have hOuterInt : Integrable (fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
      (∏ x : TorusSite L, ∏ i : Fin 3,
        bondKernel Nτ N βt (tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x)
          (tempPrefixProd q.1 (Nτ - 1) le_rfl (stepTorus x i) * q.2 (stepTorus x i))) *
        f (fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x)) (μI.prod (μSite L N)) := by
    have hL := hJointInt.integral_prod_left
    have hEqL : (fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
        ∫ Us, sunTorusAnisoWeight N βt 0 (split.symm (q, Us)) *
          f (fun x => sunTorusPolyakovHol (split.symm (q, Us)) x) ∂μS) =
        fun q => (∏ x : TorusSite L, ∏ i : Fin 3,
          bondKernel Nτ N βt (tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x)
            (tempPrefixProd q.1 (Nτ - 1) le_rfl (stepTorus x i) * q.2 (stepTorus x i))) *
          f (fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) := funext fun ⟨Ui, Ul⟩ => hInnerS Ui Ul
    rwa [hEqL] at hL
  have hSwapOuter : (∫ q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N),
      ∫ Us : (TorusSite L × Fin 3) → Fin Nτ → CompactSU N,
        sunTorusAnisoWeight N βt 0 (split.symm (q, Us)) *
          f (fun x => sunTorusPolyakovHol (split.symm (q, Us)) x) ∂μS ∂(μI.prod (μSite L N))) =
      ∫ Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N,
        ∫ Ul : TorusSite L → CompactSU N,
          (∏ x : TorusSite L, ∏ i : Fin 3,
            bondKernel Nτ N βt (tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x)
              (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus x i) * Ul (stepTorus x i))) *
            f (fun x => tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x) ∂(μSite L N) ∂μI := by
    have hEqL : (fun q : (TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N) =>
        ∫ Us, sunTorusAnisoWeight N βt 0 (split.symm (q, Us)) *
          f (fun x => sunTorusPolyakovHol (split.symm (q, Us)) x) ∂μS) =
        fun q => (∏ x : TorusSite L, ∏ i : Fin 3,
          bondKernel Nτ N βt (tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x)
            (tempPrefixProd q.1 (Nτ - 1) le_rfl (stepTorus x i) * q.2 (stepTorus x i))) *
          f (fun x => tempPrefixProd q.1 (Nτ - 1) le_rfl x * q.2 x) := funext fun ⟨Ui, Ul⟩ => hInnerS Ui Ul
    rw [hEqL, integral_prod _ hOuterInt]
  rw [hSwapOuter]
  have hShiftL : ∀ Ui : TorusSite L × Fin (Nτ - 1) → CompactSU N,
      (∫ Ul : TorusSite L → CompactSU N,
        (∏ x : TorusSite L, ∏ i : Fin 3,
          bondKernel Nτ N βt (tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x)
            (tempPrefixProd Ui (Nτ - 1) le_rfl (stepTorus x i) * Ul (stepTorus x i))) *
          f (fun x => tempPrefixProd Ui (Nτ - 1) le_rfl x * Ul x) ∂(μSite L N)) =
      ∫ W : TorusSite L → CompactSU N,
        (∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) * f W
        ∂(μSite L N) := fun Ui =>
    (mp_piCoordEquivSU (fun x => mulLeftMEquivSU (tempPrefixProd Ui (Nτ - 1) le_rfl x))
      fun x => measurePreserving_mul_left (suNHaarMeasure N) _).integral_comp'
      (g := fun W => (∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) * f W)
  simp_rw [hShiftL]
  rw [integral_const, Measure.real, hProbI.measure_univ, ENNReal.toReal_one, one_smul]

/-- Exact `β_s = 0` partition-function representation in terms of `bondKernel`. -/
lemma sunPerZ_betaS0_eq (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] (βt : ℝ) :
    sunPerZ Nτ L N βt 0 =
      ∫ W : TorusSite L → CompactSU N,
        ∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))
        ∂(μSite L N) := by
  have h := integral_sunTorusAnisoWeight_betaS0 (Nτ := Nτ) (L := L) (N := N) βt
    (f := fun _ => (1 : ℝ)) aestronglyMeasurable_const ⟨1, fun _ => by norm_num⟩
  simpa only [sunPerZ, mul_one] using h

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

