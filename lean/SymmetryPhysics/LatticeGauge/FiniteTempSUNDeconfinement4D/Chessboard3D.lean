/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.Chessboard1D

/-!
# Heterogeneous 3D Chessboard Inequality on `S¹_{N_τ} × (ZMod (2 * M))³`

Iterates `sunTorus_chessboard_1d_hetero` along spatial axes `0, 1, 2` to establish:
1. `sunTorus_chessboard_3d_hetero`:
   `𝔼[∏_c H_c (tileMap3 c U)]^{(2 M)³} ≤ ∏_c 𝔼[∏_{c'} H_c (tileMap3 c' U)]`.
2. `sunTorus_chessboard_3d_indicator`:
   `𝔼[∏_{c ∈ C} 1_E(tileMap3 c U)]^{(2 M)³} ≤ 𝔼[∏_{c ∈ T³} 1_E(tileMap3 c U)]^{|C|}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Real

noncomputable section

/-- **Heterogeneous 3D Chessboard Inequality on `S¹_{N_τ} × (ZMod (2 * M))³`:**
for any `M ≥ 1`, arbitrary `β_t, β_s ∈ ℝ`, and bounded nonnegative measurable unit-cube observables
`H : TorusSite (2 * M) → SUNTorusConfig → ℝ`,
`𝔼[∏_c H_c (tileMap3 c U)]^{(2M)³} ≤ ∏_c 𝔼[∏_{c'} H_c (tileMap3 c' U)]`. -/
theorem sunTorus_chessboard_3d_hetero {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M)
    (βt βs : ℝ) (H : TorusSite (2 * M) → SUNTorusConfig Nτ (2 * M) N → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hHm : ∀ c, Measurable (H c)) (hHnn : ∀ c U, 0 ≤ H c U) (hHbd : ∀ c U, H c U ≤ B)
    (hHsup : ∀ c U V, (∀ e, linkInUnitCube e → U e = V e) → H c U = H c V) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    (sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ c : TorusSite (2 * M), H c (tileMap3 c U))) ^ ((2 * M) ^ 3) ≤
      ∏ c : TorusSite (2 * M), sunPerExpectR Nτ (2 * M) N βt βs
        (fun U => ∏ c' : TorusSite (2 * M), H c (tileMap3 c' U)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  let K := 2 * M
  let mkSite : Fin K → Fin K → Fin K → TorusSite K := fun i0 i1 i2 a =>
    match a with
    | ⟨0, _⟩ => (i0.1 : ZMod K)
    | ⟨1, _⟩ => (i1.1 : ZMod K)
    | ⟨2, _⟩ => (i2.1 : ZMod K)
  let hmkEquiv : (Fin K × Fin K × Fin K) ≃ TorusSite K :=
    { toFun := fun ⟨i0, i1, i2⟩ => mkSite i0 i1 i2
      invFun := fun c => (⟨(c 0).val, ZMod.val_lt _⟩, ⟨(c 1).val, ZMod.val_lt _⟩, ⟨(c 2).val, ZMod.val_lt _⟩)
      left_inv := fun ⟨i0, i1, i2⟩ => by
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          simp [mkSite, Nat.mod_eq_of_lt i0.2, Nat.mod_eq_of_lt i1.2, Nat.mod_eq_of_lt i2.2]
      right_inv := fun c => by
        funext a; fin_cases a <;> simp [mkSite] }
  have hmk : ∀ i0 i1 i2, hmkEquiv (i0, i1, i2) = mkSite i0 i1 i2 := fun _ _ _ => rfl
  have hTile : ∀ (i0 i1 i2 : Fin K) (U : SUNTorusConfig Nτ K N),
      tileMap3 (mkSite i0 i1 i2) U =
        torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U)) := fun i0 i1 i2 U => by
    simp [tileMap3, mkSite, ZMod.val_natCast_of_lt i0.2, ZMod.val_natCast_of_lt i1.2, ZMod.val_natCast_of_lt i2.2]
  have hProd3 : ∀ (G : TorusSite K → SUNTorusConfig Nτ K N → ℝ) (U : SUNTorusConfig Nτ K N),
      (∏ c : TorusSite K, G c (tileMap3 c U)) =
        ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          G (mkSite i0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))) := fun G U => by
    rw [← Equiv.prod_comp hmkEquiv (fun c => G c (tileMap3 c U))]
    simp_rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i1 _ =>
      Finset.prod_congr rfl fun i2 _ => by rw [hmk, hTile]
  -- Step 1: Axis 0 chessboard
  let H0 : Fin K → SUNTorusConfig Nτ K N → ℝ := fun i0 U =>
    ∏ i1 : Fin K, ∏ i2 : Fin K, H (mkSite i0 i1 i2) (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))
  have hStep0 : (sunPerExpectR Nτ K N βt βs (fun U => ∏ c : TorusSite K, H c (tileMap3 c U))) ^ K ≤
      ∏ c0 : Fin K, sunPerExpectR Nτ K N βt βs
        (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U)))) := by
    have hEqL : (fun U => ∏ c : TorusSite K, H c (tileMap3 c U)) =
        fun U => ∏ i0 : Fin K, H0 i0 (torusStripMap 0 i0.1 U) := funext fun U => by
      rw [hProd3]; refine Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i1 _ =>
        Finset.prod_congr rfl fun i2 _ => ?_
      rw [torusStripMap_comm_ne (by decide : (0 : Fin 3) ≠ 1), torusStripMap_comm_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hEqL]
    refine (sunTorus_chessboard_1d_hetero hM 0 βt βs H0 (pow_nonneg hB (K * K))
      (fun i0 => Finset.measurable_prod _ fun i1 _ => Finset.measurable_prod _ fun i2 _ =>
        (hHm _).comp ((torusStripMap 1 i1.1).measurable.comp (torusStripMap 2 i2.1).measurable))
      (fun i0 U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _)
      (fun i0 U => (Finset.prod_le_prod (g := fun _ : Fin K => B ^ K)
        (fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) fun _ _ =>
        (Finset.prod_le_prod (g := fun _ : Fin K => B) (fun _ _ => hHnn _ _) fun _ _ => hHbd _ _).trans_eq (by simp [K])).trans_eq
        (by simp [K]; rw [← pow_mul]))
      (fun i0 U V hUV => Finset.prod_congr rfl fun i1 _ => Finset.prod_congr rfl fun i2 _ =>
        hHsup _ _ _ fun e he => unitStrip_preserved_other_axis (by decide : (0 : Fin 3) ≠ 1) i1.1
          (unitStrip_preserved_other_axis (by decide : (0 : Fin 3) ≠ 2) i2.1 hUV) e (he 0))).trans_eq ?_
    refine Finset.prod_congr rfl fun c0 _ => congrArg (sunPerExpectR Nτ K N βt βs) (funext fun U =>
      Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i1 _ => Finset.prod_congr rfl fun i2 _ => by
        rw [torusStripMap_comm_ne (by decide : (0 : Fin 3) ≠ 1), torusStripMap_comm_ne (by decide : (0 : Fin 3) ≠ 2)])
  -- Step 2: Axis 1 chessboard for each `c0`
  have hStep1 : ∀ c0 : Fin K,
      (sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K ≤
      ∏ c1 : Fin K, sunPerExpectR Nτ K N βt βs
        (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U)))) := fun c0 => by
    let H1 : Fin K → SUNTorusConfig Nτ K N → ℝ := fun i1 U =>
      ∏ i0 : Fin K, ∏ i2 : Fin K, H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 2 i2.1 U))
    have hEqL : (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U)))) =
        fun U => ∏ i1 : Fin K, H1 i1 (torusStripMap 1 i1.1 U) := funext fun U => by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i1 _ => Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i2 _ => ?_
      rw [torusStripMap_comm_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [hEqL]
    refine (sunTorus_chessboard_1d_hetero hM 1 βt βs H1 (pow_nonneg hB (K * K))
      (fun i1 => Finset.measurable_prod _ fun i0 _ => Finset.measurable_prod _ fun i2 _ =>
        (hHm _).comp ((torusStripMap 0 i0.1).measurable.comp (torusStripMap 2 i2.1).measurable))
      (fun i1 U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _)
      (fun i1 U => (Finset.prod_le_prod (g := fun _ : Fin K => B ^ K)
        (fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) fun _ _ =>
        (Finset.prod_le_prod (g := fun _ : Fin K => B) (fun _ _ => hHnn _ _) fun _ _ => hHbd _ _).trans_eq (by simp [K])).trans_eq
        (by simp [K]; rw [← pow_mul]))
      (fun i1 U V hUV => Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i2 _ =>
        hHsup _ _ _ fun e he => unitStrip_preserved_other_axis (by decide : (1 : Fin 3) ≠ 0) i0.1
          (unitStrip_preserved_other_axis (by decide : (1 : Fin 3) ≠ 2) i2.1 hUV) e (he 1))).trans_eq ?_
    refine Finset.prod_congr rfl fun c1 _ => congrArg (sunPerExpectR Nτ K N βt βs) (funext fun U => by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i1 _ => Finset.prod_congr rfl fun i2 _ => ?_
      rw [torusStripMap_comm_ne (by decide : (1 : Fin 3) ≠ 2)])
  -- Step 3: Axis 2 chessboard for each `(c0, c1)`
  have hStep2 : ∀ c0 c1 : Fin K,
      (sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K ≤
      ∏ c2 : Fin K, sunPerExpectR Nτ K N βt βs
        (fun U => ∏ c' : TorusSite K, H (mkSite c0 c1 c2) (tileMap3 c' U)) := fun c0 c1 => by
    let H2 : Fin K → SUNTorusConfig Nτ K N → ℝ := fun i2 U =>
      ∏ i0 : Fin K, ∏ i1 : Fin K, H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 U))
    have hEqL : (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
          H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U)))) =
        fun U => ∏ i2 : Fin K, H2 i2 (torusStripMap 2 i2.1 U) := funext fun U => by
      calc (∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
              H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))
          = ∏ i0 : Fin K, ∏ i2 : Fin K, ∏ i1 : Fin K,
              H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))) :=
            Finset.prod_congr rfl fun _ _ => Finset.prod_comm
        _ = ∏ i2 : Fin K, H2 i2 (torusStripMap 2 i2.1 U) := Finset.prod_comm
    rw [hEqL]
    refine (sunTorus_chessboard_1d_hetero hM 2 βt βs H2 (pow_nonneg hB (K * K))
      (fun i2 => Finset.measurable_prod _ fun i0 _ => Finset.measurable_prod _ fun i1 _ =>
        (hHm _).comp ((torusStripMap 0 i0.1).measurable.comp (torusStripMap 1 i1.1).measurable))
      (fun i2 U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _)
      (fun i2 U => (Finset.prod_le_prod (g := fun _ : Fin K => B ^ K)
        (fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) fun _ _ =>
        (Finset.prod_le_prod (g := fun _ : Fin K => B) (fun _ _ => hHnn _ _) fun _ _ => hHbd _ _).trans_eq (by simp [K])).trans_eq
        (by simp [K]; rw [← pow_mul]))
      (fun i2 U V hUV => Finset.prod_congr rfl fun i0 _ => Finset.prod_congr rfl fun i1 _ =>
        hHsup _ _ _ fun e he => unitStrip_preserved_other_axis (by decide : (2 : Fin 3) ≠ 0) i0.1
          (unitStrip_preserved_other_axis (by decide : (2 : Fin 3) ≠ 1) i1.1 hUV) e (he 2))).trans_eq ?_
    refine Finset.prod_congr rfl fun c2 _ => congrArg (sunPerExpectR Nτ K N βt βs) (funext fun U => by
      rw [hProd3 (fun _ => H (mkSite c0 c1 c2)) U]
      dsimp only [H2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i0 _ => ?_
      rw [Finset.prod_comm])
  -- Combine the three steps: `E^{K^3} = ((E^K)^K)^K`
  have hE_nn : ∀ f : SUNTorusConfig Nτ K N → ℝ, (∀ U, 0 ≤ f U) → 0 ≤ sunPerExpectR Nτ K N βt βs f := fun f hf =>
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le (hf U))
      (sunPerZ_pos Nτ K N βt βs).le
  have hComb : (sunPerExpectR Nτ K N βt βs (fun U => ∏ c : TorusSite K, H c (tileMap3 c U))) ^ (K ^ 3) ≤
      ∏ c0 : Fin K, ∏ c1 : Fin K, ∏ c2 : Fin K,
        sunPerExpectR Nτ K N βt βs (fun U => ∏ c' : TorusSite K, H (mkSite c0 c1 c2) (tileMap3 c' U)) := by
    calc (sunPerExpectR Nτ K N βt βs (fun U => ∏ c : TorusSite K, H c (tileMap3 c U))) ^ (K ^ 3)
        = (((sunPerExpectR Nτ K N βt βs (fun U => ∏ c : TorusSite K, H c (tileMap3 c U))) ^ K) ^ K) ^ K := by
          rw [← pow_mul, ← pow_mul]; ring
      _ ≤ ((∏ c0 : Fin K, sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
              H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K) ^ K := by
          refine pow_le_pow_left₀ (pow_nonneg (pow_nonneg (hE_nn _ fun _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _) _) ?_ K
          exact pow_le_pow_left₀ (pow_nonneg (hE_nn _ fun _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _) hStep0 K
      _ = (∏ c0 : Fin K, (sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
              H (mkSite c0 i1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K) ^ K := by
          rw [Finset.prod_pow]
      _ ≤ (∏ c0 : Fin K, ∏ c1 : Fin K, sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
              H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => pow_nonneg (hE_nn _ fun _ =>
            Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _)
            (Finset.prod_le_prod (fun _ _ => pow_nonneg (hE_nn _ fun _ =>
              Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _)
              fun c0 _ => hStep1 c0) K
      _ = ∏ c0 : Fin K, ∏ c1 : Fin K, (sunPerExpectR Nτ K N βt βs (fun U => ∏ i0 : Fin K, ∏ i1 : Fin K, ∏ i2 : Fin K,
              H (mkSite c0 c1 i2) (torusStripMap 0 i0.1 (torusStripMap 1 i1.1 (torusStripMap 2 i2.1 U))))) ^ K := by
          rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ c0 : Fin K, ∏ c1 : Fin K, ∏ c2 : Fin K,
            sunPerExpectR Nτ K N βt βs (fun U => ∏ c' : TorusSite K, H (mkSite c0 c1 c2) (tileMap3 c' U)) :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hE_nn _ fun _ =>
            Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _)
            fun c0 _ => Finset.prod_le_prod (fun _ _ => pow_nonneg (hE_nn _ fun _ =>
              Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hHnn _ _) _)
              fun c1 _ => hStep2 c0 c1
  refine hComb.trans_eq ?_
  rw [← Equiv.prod_comp hmkEquiv (fun c => sunPerExpectR Nτ K N βt βs (fun U => ∏ c' : TorusSite K, H c (tileMap3 c' U)))]
  simp_rw [Fintype.prod_prod_type]; rfl

/-- **3D Chessboard Indicator Subset Bound:**
for any measurable unit-cube event `E` and any tile subset `C ⊆ (ZMod (2 * M))³`,
`𝔼[∏_{c ∈ C} 1_E(tileMap3 c U)]^{(2M)³} ≤ 𝔼[∏_{c ∈ T³} 1_E(tileMap3 c U)]^{|C|}`. -/
theorem sunTorus_chessboard_3d_indicator {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M) (βt βs : ℝ)
    (E : Set (SUNTorusConfig Nτ (2 * M) N)) (hEm : MeasurableSet E)
    (hEsup : ∀ U V, (∀ e, linkInUnitCube e → U e = V e) → (U ∈ E ↔ V ∈ E))
    (C : Finset (TorusSite (2 * M))) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    (sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ c ∈ C, E.indicator (fun _ => (1 : ℝ)) (tileMap3 c U))) ^ ((2 * M) ^ 3) ≤
      (sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ c : TorusSite (2 * M),
        E.indicator (fun _ => (1 : ℝ)) (tileMap3 c U))) ^ C.card := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let H : TorusSite (2 * M) → SUNTorusConfig Nτ (2 * M) N → ℝ := fun c U =>
    if c ∈ C then E.indicator (fun _ => (1 : ℝ)) U else 1
  have h1 : (fun U => ∏ c ∈ C, E.indicator (fun _ => (1 : ℝ)) (tileMap3 c U)) =
      fun U => ∏ c : TorusSite (2 * M), H c (tileMap3 c U) := funext fun U => by
    dsimp only [H]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext c; simp) fun _ _ => rfl
  have hOne : sunPerExpectR Nτ (2 * M) N βt βs (fun _ => (1 : ℝ)) = 1 := by
    unfold sunPerExpectR
    simp only [mul_one]
    exact div_self (sunPerZ_pos Nτ (2 * M) N βt βs).ne'
  rw [h1]
  refine (sunTorus_chessboard_3d_hetero hM βt βs H (by norm_num : (0 : ℝ) ≤ 1)
    (fun c => by dsimp only [H]; split_ifs; exact measurable_const.indicator hEm; exact measurable_const)
    (fun c U => by dsimp only [H]; split_ifs; exact Set.indicator_nonneg (fun _ _ => by norm_num) _; norm_num)
    (fun c U => by dsimp only [H]; split_ifs; exact Set.indicator_le_self' (fun _ _ => by norm_num) _; exact le_rfl)
    (fun c U V hUV => by
      dsimp only [H]; split_ifs
      · by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hEsup U V hUV).mp hU)]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun hV => hU ((hEsup U V hUV).mpr hV))]
      · rfl)).trans_eq ?_
  have hterm : ∀ c : TorusSite (2 * M),
      sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ c' : TorusSite (2 * M), H c (tileMap3 c' U)) =
        if c ∈ C then sunPerExpectR Nτ (2 * M) N βt βs
          (fun U => ∏ c' : TorusSite (2 * M), E.indicator (fun _ => (1 : ℝ)) (tileMap3 c' U))
        else 1 := fun c => by
    dsimp only [H]; split_ifs
    · rfl
    · simp only [Finset.prod_const_one]; exact hOne
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1; simp

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
