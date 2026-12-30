/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterKP
import SymmetryPhysics.LatticeGauge.FradkinShenker.SUNStringBreaking
import SymmetryPhysics.LatticeGauge.LatticeQCD.QCDOSBulk
import SymmetryPhysics.LatticeGauge.LatticeQCD.FullQCDCluster
import SymmetryPhysics.LatticeGauge.SUN.D4WilsonLoopAlg

/-!
# Fixed-Coupling Bare Wilson-Loop Perimeter Law & String Breaking in 4D Wilson Lattice QCD (`N ≥ 3`, All `N_f ≥ 1`)

Proves the fixed-coupling bare Wilson-loop perimeter-law lower bound and string breaking against
the pure-gauge `SU(N)` area law in 4D `SU(N)` (`N ≥ 3`, including the physical QCD gauge group
`SU(3)`) dynamical Wilson-fermion Lattice QCD with `N_f ≥ 1` degenerate flavors (including
`N_f = 2`), in the deep strong-coupling, extremely heavy-quark regime (far from any continuum
scaling limit; at `SU(3), N_f = 2`, the window forces `κ ≲ 2⁻¹⁷⁵` and `β ≲ 2⁻⁸⁷⁹`):

- **Explicit `(N, N_f)` Fixed-Coupling Window (`InBareWilsonPerimWindow N Nf β κ`):**
  `0 < β ∧ 0 < κ ∧ 2^164 * Nf^3 * N^5 * κ ≤ 1 ∧ 2^168 * Nf^4 * N^4 * (exp (2β) - 1) ≤ κ^4`,
  strictly independent of finite-volume box size `L` and rectangle dimensions `R, T`, and lying
  simultaneously inside BOTH `InCoupledQCDWindow N Nf β κ` (giving exhaustion-independent
  infinite-volume bulk expectations) AND `InStrongCouplingWindow β` (giving the pure-gauge `SU(N)`
  area-law upper bound at the exact same `(β, κ)`).

Main results:
1. **Finite-Volume Fixed-Coupling Bare Wilson-Loop Perimeter Law (`qcdWilsonExpectAt_perimeter_lower`,
   `qcdWilsonExpect_perimeter_lower`):**
   On every `(y₀, z₀)`-symmetric 4D open box `L`, for all `1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`,
   `(qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im = 0` and
   `((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re`.
2. **Infinite-Volume Bulk `ℤ⁴` Fixed-Coupling Bare Wilson-Loop Perimeter Law
   (`qcdBulkExpect_rectWilsonLoop_perimeter_lower`):**
   For every `R ≥ 1, T ≥ 1`, passing via `centeredBox m` and `tendsto_qcdExpectBox_arbitrary_exhaustion`,
   `(qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).im = 0` and
   `((Nf : ℝ) / (2 * (N : ℝ))) * Real.exp (-(-Real.log κ) * ((2 * (R + T) : ℕ) : ℝ)) ≤
     (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re`.
3. **Fixed-Coupling Bare Wilson-Loop String Breaking vs. Pure-Gauge `SU(N)` Area Law
   (`qcd_bareWilson_breaks_pureGauge_area_law`, `su3_nf2_fixed_coupling_bare_wilson_string_breaking_benchmark`,
   `qcd_4d_fixed_coupling_bare_wilson_perimeter_and_string_breaking_master`):**
   At the exact same fixed `(β, κ)` in `InBareWilsonPerimWindow N Nf β κ`, for all `R, T ≥ R_c`,
   both the finite-volume and infinite-volume dynamical-quark bare Wilson loops strictly exceed
   the pure-gauge `SU(N)` area-law upper bound `exp (-suNCoupledStringTension β * (R * T))`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUND4Bulk SymmetryPhysics.LatticeGauge.SUND4OSBulk
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (BoxZ4 centeredBox embedSiteZ4 embedLinkZ4 site03Z4 rectLink0Z4 rectLink3Z4)
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open Filter Topology MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Finite-Volume Fixed-Coupling Bare Wilson-Loop Perimeter-Law Lower Bound -/

section FiniteVolumePerimeter

/-- **Finite-Volume Fixed-Coupling Bare Wilson-Loop Perimeter-Law Lower Bound (`N ≥ 3`, All `N_f ≥ 1`):**
at every fixed `(β, κ)` in `InBareWilsonPerimWindow N Nf β κ`, on every `(y₀, z₀)`-symmetric 4D open
box `L` and every `rp : RectParams L` (`R, T ≥ 1`), the bare Wilson-loop expectation is real and obeys
`((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (rp.R + rp.T)) ≤ (qcdWilsonExpectAt N Nf rp β κ).re`. -/
theorem qcdWilsonExpectAt_perimeter_lower {L : Fin 4 → ℕ} {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    (rp : RectParams L) {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    (qcdWilsonExpectAt N Nf rp β κ).im = 0 ∧
    ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (rp.R + rp.T)) ≤ (qcdWilsonExpectAt N Nf rp β κ).re := by
  have hκ : 0 < κ := hW.2.1
  have hBRpos : 0 < bareRingVal N Nf rp.perim κ := bareRingVal_pos (by omega) hNf hκ
  have hSup := qcdWilsonExpectAt_eq_superRatio (N := N) (by omega) hNf hκ rp β
  have hDen := qcdPartitionFnCoupled_eq_polymerZ_orbit (L := L) (Nf := Nf) (N := N) β κ
  have hKP := koteckyPreissCond_bareWilson_and_touch_bounds hN hNf rp hW
  set Z_num := polymerZ (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (SuperBox rp)
  set Z_mid := polymerZ (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (SuperBox rp \ SuperTouchC rp)
  set Z_den := polymerZ (@bulkIncompatR L) (fun γ => (zBulk N Nf β κ γ : ℂ)) (BulkBox L)
  have hPosMid : 0 < Z_mid.re :=
    (polymerZ_real_pos_and_erase_lower (superIncompat_refl rp) (fun _ _ h => superIncompat_symm rp h)
      hKP.1 (SuperBox rp \ SuperTouchC rp) Finset.sdiff_subset).1
  have hPosDen : 0 < Z_den.re :=
    (polymerZ_real_pos_and_erase_lower bulkIncompatR_refl (fun _ _ h => bulkIncompatR_symm h)
      hKP.2.1 (BulkBox L) Finset.Subset.rfl).1
  have hZβNe : (((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
  have hC : qcdWilsonExpectAt N Nf rp β κ =
      ((bareRingVal N Nf rp.perim κ * (Z_num.re / Z_den.re) : ℝ) : ℂ) := by
    have hRnum := polymerZ_real_eq_ofReal (incompat := superIncompat rp) (zSuper rp N Nf β κ) (SuperBox rp)
    have hRden := polymerZ_real_eq_ofReal (incompat := @bulkIncompatR L) (zBulk N Nf β κ) (BulkBox L)
    change Z_num = (Z_num.re : ℂ) at hRnum; change Z_den = (Z_den.re : ℂ) at hRden
    unfold qcdWilsonExpectAt
    rw [hSup.2, hDen, mul_assoc, mul_div_mul_left _ _ hZβNe]
    change (((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) * Z_num) / Z_den = _
    rw [hRnum, hRden]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_re, mul_div_assoc]
  have hRatio1 : Real.exp (-(1 / 4 : ℝ) * (rp.perim : ℝ)) ≤ Z_num.re / Z_mid.re := by
    have hSub : SuperTouchC rp ⊆ SuperBox rp := by unfold SuperTouchC; exact Finset.filter_subset _ _
    have hR := (polymerZ_real_sdiff_ratio_lower (superIncompat_refl rp) (fun _ _ h => superIncompat_symm rp h)
      hKP.1 hSub).1
    exact (Real.exp_le_exp.mpr (by linarith [hKP.2.2.1])).trans hR
  have hRatio2 : Real.exp (-(1 / 4 : ℝ) * (rp.perim : ℝ)) ≤ Z_mid.re / Z_den.re := by
    have hSub : BulkTouchC rp ⊆ BulkBox L := by unfold BulkTouchC; exact Finset.filter_subset _ _
    have hR := (polymerZ_real_sdiff_ratio_lower bulkIncompatR_refl (fun _ _ h => bulkIncompatR_symm h)
      hKP.2.1 hSub).2
    rw [← hSup.1] at hR
    exact (Real.exp_le_exp.mpr (by linarith [hKP.2.2.2])).trans hR
  have hHalfExp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  refine ⟨by rw [hC, Complex.ofReal_im], ?_⟩
  rw [hC, Complex.ofReal_re, ← div_mul_div_cancel₀ (a := Z_num.re) (c := Z_den.re) hPosMid.ne']
  have hLead : ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (rp.R + rp.T)) ≤
      bareRingVal N Nf rp.perim κ * (Real.exp (-(1 / 4 : ℝ) * (rp.perim : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (rp.perim : ℝ))) := by
    unfold bareRingVal RectParams.perim
    rw [← Real.exp_add, show -(1 / 4 : ℝ) * ((2 * (rp.R + rp.T) : ℕ) : ℝ) + -(1 / 4 : ℝ) * ((2 * (rp.R + rp.T) : ℕ) : ℝ) =
      ((2 * (rp.R + rp.T) : ℕ) : ℝ) * (-(1 / 2 : ℝ)) by ring, Real.exp_nat_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le ?_ _) (by positivity)
    calc κ = 2 * κ * (1 / 2) := by ring
      _ ≤ 2 * κ * Real.exp (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hHalfExp (by positivity)
  exact hLead.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hRatio1 hRatio2 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hRatio1)) hBRpos.le)

/-- Exact identification of `qcdWilsonExpectAt` at anchor `x₀ = t₀ = 0` with `qcdWilsonExpect`. -/
lemma qcdWilsonExpectAt_zero_eq {L : Fin 4 → ℕ} (N Nf : ℕ) (rp : RectParams L)
    (hx0 : rp.x₀ = 0) (ht0 : rp.t₀ = 0) (β κ : ℝ) :
    qcdWilsonExpectAt N Nf rp β κ =
      qcdWilsonExpect N Nf L rp.R rp.T (by simpa [hx0] using rp.hxR) (by simpa [ht0] using rp.htT) rp.y₀ rp.z₀ β κ := by
  unfold qcdWilsonExpectAt qcdWilsonExpect
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; rw [rectWilsonLoopAt_zero_eq_wilsonLoop4D N rp hx0 ht0 U]

/-- **Finite-Volume Fixed-Coupling Bare Wilson-Loop Perimeter Law for `qcdWilsonExpect` (`N ≥ 3`, All `N_f ≥ 1`):**
on every `(y₀, z₀)`-symmetric 4D open box `L`, for all `1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`, and every fixed
`(β, κ)` in `InBareWilsonPerimWindow N Nf β κ`:
`(qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im = 0` and
`((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re`. -/
theorem qcdWilsonExpect_perimeter_lower {L : Fin 4 → ℕ} {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3)
    {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)} (hsym : IsSymmYZ L y₀ z₀)
    {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im = 0 ∧
    ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re := by
  let rp : RectParams L := ⟨0, 0, R, T, hR1, hT1, by simpa using hR, by simpa using hT, y₀, z₀, hsym⟩
  simpa only [qcdWilsonExpectAt_zero_eq N Nf rp rfl rfl β κ] using
    qcdWilsonExpectAt_perimeter_lower hN hNf rp hW

end FiniteVolumePerimeter

/-! ### 2. Centered-Box Identification & Infinite-Volume Bulk `ℤ⁴` Perimeter-Law Lower Bound -/

section BulkInfiniteVolume

private def centeredRectParams (m R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hRm : R ≤ m) (hTm : T ≤ m) :
    RectParams (centeredBox m).L where
  x₀ := m
  t₀ := m
  R := R
  T := T
  hR1 := hR1
  hT1 := hT1
  hxR := by change m + R ≤ 2 * m; omega
  htT := by change m + T ≤ 2 * m; omega
  y₀ := ⟨m, by change m < 2 * m + 1; omega⟩
  z₀ := ⟨m, by change m < 2 * m + 1; omega⟩
  hsym := ⟨by change 2 * m = 2 * m; rfl, by change 2 * m = 2 * m; rfl⟩

private lemma orientedListProd_eq_map_prod {L : Fin 4 → ℕ} {N : ℕ} (U : Config4D N L)
    (l : List (Link4D L × Bool)) :
    orientedListProd U l = (l.map (orientedLinkMat U)).prod := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [orientedListProd, ih]

private lemma orientedListProd_append {L : Fin 4 → ℕ} {N : ℕ} (U : Config4D N L)
    (l₁ l₂ : List (Link4D L × Bool)) :
    orientedListProd U (l₁ ++ l₂) = orientedListProd U l₁ * orientedListProd U l₂ := by
  simp only [orientedListProd_eq_map_prod, List.map_append, List.prod_append]

private lemma prodPath_val_eq_listProd {N : ℕ} :
    ∀ {n : ℕ} (f : Fin n → CompactSU N),
      (prodPath f).1 = ((List.finRange n).map fun i => (f i).1).prod
  | 0, _ => rfl
  | n + 1, f => by
    rw [prodPath_succ, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    exact congrArg ((f 0).1 * ·) (prodPath_val_eq_listProd fun i : Fin n => f i.succ)

private lemma prodPath_inv_val_eq_listProd {N : ℕ} :
    ∀ {n : ℕ} (f : Fin n → CompactSU N),
      (prodPath f)⁻¹.1 = ((List.finRange n).map fun i => (f ⟨n - 1 - i.1, by omega⟩)⁻¹.1).prod
  | 0, _ => by simp [prodPath]
  | n + 1, f => by
    have hlast : prodPath f = prodPath (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
      unfold prodPath; rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    rw [hlast, mul_inv_rev, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    change (f (Fin.last n))⁻¹.1 * (prodPath (fun i : Fin n => f i.castSucc))⁻¹.1 = _
    rw [prodPath_inv_val_eq_listProd (fun i : Fin n => f i.castSucc)]
    refine congrArg₂ (· * ·) (by
      have hidx : (Fin.last n : Fin (n + 1)) = ⟨n + 1 - 1 - (0 : Fin (n + 1)).1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]) ?_
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    dsimp only [Function.comp_apply]
    have hidx : (⟨n - 1 - i.1, by omega⟩ : Fin n).castSucc = ⟨n + 1 - 1 - i.succ.1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx]

private lemma rectWilsonLoopAt_centered_eq {N m R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hRm : R ≤ m) (hTm : T ≤ m) (U : Config4D N (centeredBox m).L) :
    (wilsonLoopObs N (rectClosedLoop 0 R T)).1 (extendBoxSUN (centeredBox m).lo U) =
      rectWilsonLoopAt N (centeredRectParams m R T hR1 hT1 hRm hTm) U := by
  set rp := centeredRectParams m R T hR1 hT1 hRm hTm
  rw [wilsonLoopObs_rectClosedLoop, wilsonLoopSUNZ4, rectWilsonLoopAt]
  congr 1; congr 1
  let L0 := (List.finRange R).map fun x : Fin R => rectOrientedLinkAt rp ⟨x.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
  let L1 := (List.finRange T).map fun t : Fin T => rectOrientedLinkAt rp ⟨R + t.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
  let L2 := (List.finRange R).map fun x : Fin R => rectOrientedLinkAt rp ⟨R + T + x.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
  let L3 := (List.finRange T).map fun t : Fin T => rectOrientedLinkAt rp ⟨2 * R + T + t.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
  have hlist : rectLoopListAt rp = L0 ++ L1 ++ L2 ++ L3 := by
    apply List.ext_getElem
    · rw [rectLoopListAt, List.length_map, List.length_finRange]
      simp only [L0, L1, L2, L3, List.length_append, List.length_map, List.length_finRange, rp, centeredRectParams, RectParams.perim]; omega
    · intro k hk1 hk2
      simp only [rectLoopListAt, List.getElem_map, List.getElem_finRange]
      by_cases h1 : k < R
      · rw [List.getElem_append_left (by simp [L0, L1, L2]; omega),
          List.getElem_append_left (by simp [L0, L1]; omega),
          List.getElem_append_left (by simp [L0]; omega)]
        simp [L0]
      · by_cases h2 : k < R + T
        · rw [List.getElem_append_left (by simp [L0, L1, L2]; omega),
            List.getElem_append_left (by simp [L0, L1]; omega),
            List.getElem_append_right (by simp [L0]; omega)]
          simp only [L0, L1, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          congr 1; exact Fin.ext (by simp; omega)
        · by_cases h3 : k < 2 * R + T
          · rw [List.getElem_append_left (by simp [L0, L1, L2]; omega),
              List.getElem_append_right (by simp [L0, L1]; omega)]
            simp only [L0, L1, L2, List.length_append, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            congr 1; exact Fin.ext (by simp; omega)
          · rw [List.getElem_append_right (by simp [L0, L1, L2]; omega)]
            simp only [L0, L1, L2, L3, List.length_append, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            congr 1; exact Fin.ext (by simp; omega)
  rw [hlist, orientedListProd_append, orientedListProd_append, orientedListProd_append]
  unfold rectLoopHolSUNZ4
  change (((prodPath _ * prodPath _) * (prodPath _)⁻¹).1 * (prodPath _)⁻¹.1) = _
  change (((prodPath _).1 * (prodPath _).1) * (prodPath _)⁻¹.1) * (prodPath _)⁻¹.1 = _
  rw [prodPath_val_eq_listProd, prodPath_val_eq_listProd, prodPath_inv_val_eq_listProd, prodPath_inv_val_eq_listProd]
  have hseg0 : ((List.finRange R).map fun x : Fin R => (extendBoxSUN (centeredBox m).lo U (rectLink0Z4 0 x.1 ((0 : SiteZ4) 3))).1).prod =
      orientedListProd U L0 := by
    rw [orientedListProd_eq_map_prod]; dsimp only [L0]; rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    let idx : Fin rp.perim := ⟨x.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
    have hlt : idx.1 < rp.R := x.2
    have hdir : (rectOrientedLinkAt rp idx).2 = true := by unfold rectOrientedLinkAt; rw [dif_pos hlt]
    rw [Function.comp_apply]; dsimp only [orientedLinkMat]; rw [if_pos hdir]
    have hemb : embedLinkZ4 (centeredBox m).lo (rectOrientedLinkAt rp idx).1 = rectLink0Z4 0 x.1 ((0 : SiteZ4) 3) := by
      unfold rectOrientedLinkAt; rw [dif_pos hlt]
      refine Prod.ext rfl (funext fun ρ => ?_)
      change embedSiteZ4 (centeredBox m).lo (rectVertAt rp idx) ρ = (rectLink0Z4 0 x.1 ((0 : SiteZ4) 3)).2 ρ
      fin_cases ρ <;>
        (simp only [embedSiteZ4, centeredBox, rectVertAt, rectLink0Z4, site03Z4]
         dsimp [rp, centeredRectParams, idx]
         try split_ifs
         all_goals (try simp))
    rw [← hemb, extendBoxSUN_embedLinkZ4]
  have hseg1 : ((List.finRange T).map fun t : Fin T => (extendBoxSUN (centeredBox m).lo U (rectLink3Z4 0 ((0 : SiteZ4) 0 + (R : ℤ)) t.1)).1).prod =
      orientedListProd U L1 := by
    rw [orientedListProd_eq_map_prod]; dsimp only [L1]; rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
    let idx : Fin rp.perim := ⟨R + t.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
    have hge : ¬(idx.1 < rp.R) := by dsimp [idx, rp, centeredRectParams]; omega
    have hlt : idx.1 < rp.R + rp.T := by dsimp [idx, rp, centeredRectParams]; omega
    have hdir : (rectOrientedLinkAt rp idx).2 = true := by unfold rectOrientedLinkAt; rw [dif_neg hge, dif_pos hlt]
    rw [Function.comp_apply]; dsimp only [orientedLinkMat]; rw [if_pos hdir]
    have hemb : embedLinkZ4 (centeredBox m).lo (rectOrientedLinkAt rp idx).1 = rectLink3Z4 0 ((0 : SiteZ4) 0 + (R : ℤ)) t.1 := by
      unfold rectOrientedLinkAt; rw [dif_neg hge, dif_pos hlt]
      refine Prod.ext rfl (funext fun ρ => ?_)
      change embedSiteZ4 (centeredBox m).lo (rectVertAt rp idx) ρ = (rectLink3Z4 0 ((0 : SiteZ4) 0 + (R : ℤ)) t.1).2 ρ
      fin_cases ρ <;>
        (simp only [embedSiteZ4, centeredBox, rectVertAt, rectLink3Z4, site03Z4]
         dsimp [rp, centeredRectParams, idx]
         try split_ifs
         all_goals (try simp))
    rw [← hemb, extendBoxSUN_embedLinkZ4]
  have hseg2 : ((List.finRange R).map fun x : Fin R => (extendBoxSUN (centeredBox m).lo U (rectLink0Z4 0 (R - 1 - x.1) ((0 : SiteZ4) 3 + (T : ℤ))))⁻¹.1).prod =
      orientedListProd U L2 := by
    rw [orientedListProd_eq_map_prod]; dsimp only [L2]; rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    let idx : Fin rp.perim := ⟨R + T + x.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
    have h1 : ¬(idx.1 < rp.R) := by dsimp [idx, rp, centeredRectParams]; omega
    have h2 : ¬(idx.1 < rp.R + rp.T) := by dsimp [idx, rp, centeredRectParams]; omega
    have h3 : idx.1 < 2 * rp.R + rp.T := by dsimp [idx, rp, centeredRectParams]; omega
    have hdir : (rectOrientedLinkAt rp idx).2 = false := by unfold rectOrientedLinkAt; rw [dif_neg h1, dif_neg h2, dif_pos h3]
    rw [Function.comp_apply]; dsimp only [orientedLinkMat]; rw [hdir, if_neg Bool.false_ne_true]
    set nxt := rectNextIdx rp idx
    have hnxt : nxt.1 = R + T + x.1 + 1 :=
      Nat.mod_eq_of_lt (by dsimp [nxt, rectNextIdx, idx, rp, centeredRectParams, RectParams.perim]; omega)
    have hemb : embedLinkZ4 (centeredBox m).lo (rectOrientedLinkAt rp idx).1 = rectLink0Z4 0 (R - 1 - x.1) ((0 : SiteZ4) 3 + (T : ℤ)) := by
      unfold rectOrientedLinkAt; rw [dif_neg h1, dif_neg h2, dif_pos h3]
      refine Prod.ext rfl (funext fun ρ => ?_)
      change embedSiteZ4 (centeredBox m).lo (rectVertAt rp nxt) ρ =
        (rectLink0Z4 0 (R - 1 - x.1) ((0 : SiteZ4) 3 + (T : ℤ))).2 ρ
      fin_cases ρ
      · simp only [embedSiteZ4, rectVertAt, rectLink0Z4, site03Z4, hnxt]
        rw [dif_neg (by dsimp [rp, centeredRectParams]; omega), dif_neg (by dsimp [rp, centeredRectParams]; omega)]
        by_cases hlt' : R + T + x.1 + 1 < 2 * rp.R + rp.T
        · rw [dif_pos hlt']; simp [centeredBox, rp, centeredRectParams]; omega
        · rw [dif_neg hlt']; simp [centeredBox, rp, centeredRectParams] at hlt' ⊢; omega
      · simp [embedSiteZ4, centeredBox, rectVertAt, rectLink0Z4, site03Z4, rp, centeredRectParams]
      · simp [embedSiteZ4, centeredBox, rectVertAt, rectLink0Z4, site03Z4, rp, centeredRectParams]
      · simp only [embedSiteZ4, rectVertAt, rectLink0Z4, site03Z4, hnxt]
        rw [dif_neg (by dsimp [rp, centeredRectParams]; omega), dif_neg (by dsimp [rp, centeredRectParams]; omega)]
        by_cases hlt' : R + T + x.1 + 1 < 2 * rp.R + rp.T
        · rw [dif_pos hlt']; simp [centeredBox, rp, centeredRectParams]
        · rw [dif_neg hlt']; simp [centeredBox, rp, centeredRectParams] at hlt' ⊢; omega
    rw [← hemb, extendBoxSUN_embedLinkZ4]
  have hseg3 : ((List.finRange T).map fun t : Fin T => (extendBoxSUN (centeredBox m).lo U (rectLink3Z4 0 ((0 : SiteZ4) 0) (T - 1 - t.1)))⁻¹.1).prod =
      orientedListProd U L3 := by
    rw [orientedListProd_eq_map_prod]; dsimp only [L3]; rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
    let idx : Fin rp.perim := ⟨2 * R + T + t.1, by unfold RectParams.perim; dsimp [rp, centeredRectParams]; omega⟩
    have h1 : ¬(idx.1 < rp.R) := by dsimp [idx, rp, centeredRectParams]; omega
    have h2 : ¬(idx.1 < rp.R + rp.T) := by dsimp [idx, rp, centeredRectParams]; omega
    have h3 : ¬(idx.1 < 2 * rp.R + rp.T) := by dsimp [idx, rp, centeredRectParams]; omega
    have hdir : (rectOrientedLinkAt rp idx).2 = false := by unfold rectOrientedLinkAt; rw [dif_neg h1, dif_neg h2, dif_neg h3]
    rw [Function.comp_apply]; dsimp only [orientedLinkMat]; rw [hdir, if_neg Bool.false_ne_true]
    set nxt := rectNextIdx rp idx
    have hnxt : nxt.1 = if 2 * R + T + t.1 + 1 = 2 * (R + T) then 0 else 2 * R + T + t.1 + 1 := by
      dsimp [nxt, rectNextIdx, idx, rp, centeredRectParams, RectParams.perim]
      split_ifs with hlast
      · rw [hlast, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hemb : embedLinkZ4 (centeredBox m).lo (rectOrientedLinkAt rp idx).1 = rectLink3Z4 0 ((0 : SiteZ4) 0) (T - 1 - t.1) := by
      unfold rectOrientedLinkAt; rw [dif_neg h1, dif_neg h2, dif_neg h3]
      refine Prod.ext rfl (funext fun ρ => ?_)
      change embedSiteZ4 (centeredBox m).lo (rectVertAt rp nxt) ρ =
        (rectLink3Z4 0 ((0 : SiteZ4) 0) (T - 1 - t.1)).2 ρ
      fin_cases ρ <;>
        (simp only [embedSiteZ4, centeredBox, rectVertAt, rectLink3Z4, site03Z4]
         try simp only [hnxt]
         dsimp [rp, centeredRectParams]
         try split_ifs
         all_goals (try simp)
         all_goals omega)
    rw [← hemb, extendBoxSUN_embedLinkZ4]
  rw [hseg0, hseg1, hseg2, hseg3]

/-- **Infinite-Volume Bulk `ℤ⁴` Fixed-Coupling Bare Wilson-Loop Perimeter-Law Lower Bound
(`N ≥ 3`, All `N_f ≥ 1`):** for EVERY `(β, κ)` in `InBareWilsonPerimWindow N Nf β κ` and ALL
`R ≥ 1, T ≥ 1`, the exhaustion-independent infinite-volume bulk expectation of the bare `R × T`
Wilson loop `wilsonLoopObs N (rectClosedLoop 0 R T)` is real and satisfies
`((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤ (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re`,
equivalently `((Nf : ℝ) / (2 * (N : ℝ))) * exp (-(-log κ) * 2 (R + T)) ≤ ...`. -/
theorem qcdBulkExpect_rectWilsonLoop_perimeter_lower {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) :
    (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).im = 0 ∧
    ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤
      (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re ∧
    ((Nf : ℝ) / (2 * (N : ℝ))) * Real.exp (-(-Real.log κ) * ((2 * (R + T) : ℕ) : ℝ)) ≤
      (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re := by
  have hTend := tendsto_qcdExpectBox_arbitrary_exhaustion N Nf centeredBox_isBoxExhaustion
    (wilsonLoopObs N (rectClosedLoop 0 R T)) (inCoupledQCDWindow_of_inBareWilsonPerimWindow hN hNf hW)
  have hEv : ∀ m : ℕ, max R T ≤ m →
      (qcdExpectBox N Nf (centeredBox m) β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).im = 0 ∧
      ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤
        (qcdExpectBox N Nf (centeredBox m) β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re := by
    intro m hm
    have hRm : R ≤ m := (le_max_left R T).trans hm
    have hTm : T ≤ m := (le_max_right R T).trans hm
    have heq : qcdExpectBox N Nf (centeredBox m) β κ (wilsonLoopObs N (rectClosedLoop 0 R T)) =
        qcdWilsonExpectAt N Nf (centeredRectParams m R T hR1 hT1 hRm hTm) β κ := by
      unfold qcdExpectBox qcdWilsonExpectAt
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only; rw [rectWilsonLoopAt_centered_eq hR1 hT1 hRm hTm U]; rfl
    rw [heq]; exact qcdWilsonExpectAt_perimeter_lower hN hNf _ hW
  have him : (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).im = 0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hTend)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max R T, fun m hm => (hEv m hm).1.symm⟩))
  have hre : ((Nf : ℝ) / (2 * (N : ℝ))) * κ ^ (2 * (R + T)) ≤
      (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hTend)
      (Filter.eventually_atTop.mpr ⟨max R T, fun m hm => (hEv m hm).2⟩)
  have hexp : Real.exp (-(-Real.log κ) * ((2 * (R + T) : ℕ) : ℝ)) = κ ^ (2 * (R + T)) := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hW.2.1]
  exact ⟨him, hre, by rwa [hexp]⟩

end BulkInfiniteVolume

/-! ### 3. Fixed-Coupling Bare Wilson-Loop String Breaking vs. Pure-Gauge `SU(N)` Area Law -/

section BareWilsonStringBreaking

/-- **Fixed-Coupling Bare Wilson-Loop String Breaking Against Pure-Gauge `SU(N)` Area Law
(`N ≥ 3`, All `N_f ≥ 1`):** for EVERY `(β, κ)` in `InBareWilsonPerimWindow N Nf β κ`, both the
dynamical-quark bare Wilson-loop perimeter lower bound and the pure-gauge `SU(N)` area-law upper
bound `exp (-suNCoupledStringTension β * (R * T))` hold at the EXACT SAME `(β, κ)`, and there
exists an explicit breaking threshold `R_c(N, Nf, β, κ) ≥ 1` such that for ALL `R ≥ R_c` and ALL
`T ≥ R_c`, both the infinite-volume bulk `ℤ⁴` and finite-volume `(y₀, z₀)`-symmetric dynamical-quark
bare Wilson loops strictly exceed the pure-gauge `SU(N)` Wilson-loop bound. -/
theorem qcd_bareWilson_breaks_pureGauge_area_law {N Nf : ℕ} (hN : 3 ≤ N) (hNf : 1 ≤ Nf)
    {β κ : ℝ} (hW : InBareWilsonPerimWindow N Nf β κ) :
    let σ := suNCoupledStringTension β
    let c₀ := (Nf : ℝ) / (2 * (N : ℝ))
    let μ := -Real.log κ
    let R_c := Nat.floor ((4 * μ + max 0 (-Real.log c₀)) / σ) + 1
    1 ≤ R_c ∧ 0 < σ ∧ 0 < μ ∧ 0 < c₀ ∧
    InCoupledQCDWindow N Nf β κ ∧ InStrongCouplingWindow β ∧
    (∀ R T : ℕ, R_c ≤ R → R_c ≤ T →
      Real.exp (-σ * ((R * T : ℕ) : ℝ)) <
        (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re) ∧
    (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
      (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
      ‖wilsonExpect4D N L R T hR hT y₀ z₀ β‖ <
        (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re) ∧
    (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
      {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)}, IsSymmYZ L y₀ z₀ →
      ‖wilsonExpect4D N L R T hR hT y₀ z₀ β‖ <
        (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re) := by
  have hQCD := inCoupledQCDWindow_of_inBareWilsonPerimWindow hN hNf hW
  have hStr := inStrongCouplingWindow_of_inBareWilsonPerimWindow hN hNf hW
  have hσ_pos : 0 < suNCoupledStringTension β := suNCoupledStringTension_pos hStr
  have hκ_pos : 0 < κ := hW.2.1
  have hκ_lt1 : κ < 1 := by
    have h1 := hQCD.2.2.1; rw [abs_of_pos hκ_pos] at h1; linarith
  have hμ_pos : 0 < -Real.log κ := by linarith [Real.log_neg hκ_pos hκ_lt1]
  have hc₀_pos : 0 < (Nf : ℝ) / (2 * (N : ℝ)) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (Nf : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  intro σ c₀ μ R_c
  have hRc1 : 1 ≤ R_c := Nat.succ_le_succ (Nat.zero_le _)
  have hStrict : ∀ R T : ℕ, R_c ≤ R → R_c ≤ T →
      Real.exp (-σ * ((R * T : ℕ) : ℝ)) < c₀ * κ ^ (2 * (R + T)) := by
    intro R T hR hT
    have hRc_gt : (4 * μ + max 0 (-Real.log c₀)) / σ < (R_c : ℝ) := by
      simp only [R_c, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hRc_mul : 4 * μ + max 0 (-Real.log c₀) < σ * (R_c : ℝ) := by
      rw [div_lt_iff₀ hσ_pos] at hRc_gt; linarith
    have hR' : (R_c : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hT' : (R_c : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hRc_pos : (0 : ℝ) < (R_c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRc1' : (1 : ℝ) ≤ (R_c : ℝ) := by exact_mod_cast hRc1
    have hRT_pos : (0 : ℝ) < (R : ℝ) * (T : ℝ) := by nlinarith
    have hRc_le_RT : (R_c : ℝ) ≤ (R : ℝ) * (T : ℝ) := by nlinarith
    have hPerim_le : (R_c : ℝ) * (2 * ((R : ℝ) + (T : ℝ))) ≤ 4 * ((R : ℝ) * (T : ℝ)) := by nlinarith
    have hLog_lt : μ * (2 * ((R : ℝ) + (T : ℝ))) + max 0 (-Real.log c₀) < σ * ((R : ℝ) * (T : ℝ)) := by
      have h1 : (R_c : ℝ) * (μ * (2 * ((R : ℝ) + (T : ℝ))) + max 0 (-Real.log c₀)) ≤
          (4 * μ + max 0 (-Real.log c₀)) * ((R : ℝ) * (T : ℝ)) := by
        have hmax0 : 0 ≤ max 0 (-Real.log c₀) := le_max_left _ _
        nlinarith
      have h2 : (4 * μ + max 0 (-Real.log c₀)) * ((R : ℝ) * (T : ℝ)) < (σ * (R_c : ℝ)) * ((R : ℝ) * (T : ℝ)) :=
        mul_lt_mul_of_pos_right hRc_mul hRT_pos
      nlinarith
    have hexp_c : Real.exp (-(max 0 (-Real.log c₀))) ≤ c₀ :=
      (Real.exp_le_exp.mpr (by linarith [le_max_right 0 (-Real.log c₀)])).trans_eq (Real.exp_log hc₀_pos)
    have hκpow : Real.exp (-μ * (2 * ((R : ℝ) + (T : ℝ)))) = κ ^ (2 * (R + T)) := by
      dsimp only [μ]; rw [neg_neg, show Real.log κ * (2 * ((R : ℝ) + (T : ℝ))) = ((2 * (R + T) : ℕ) : ℝ) * Real.log κ by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hκ_pos]
    calc Real.exp (-σ * ((R * T : ℕ) : ℝ))
        < Real.exp (-(max 0 (-Real.log c₀)) + (-μ * (2 * ((R : ℝ) + (T : ℝ))))) :=
          Real.exp_lt_exp.mpr (by push_cast; linarith)
      _ = Real.exp (-(max 0 (-Real.log c₀))) * κ ^ (2 * (R + T)) := by rw [Real.exp_add, hκpow]
      _ ≤ c₀ * κ ^ (2 * (R + T)) := mul_le_mul_of_nonneg_right hexp_c (pow_nonneg hκ_pos.le _)
  refine ⟨hRc1, hσ_pos, hμ_pos, hc₀_pos, hQCD, hStr, ?_, ?_, ?_⟩
  · intro R T hR hT
    exact lt_of_lt_of_le (hStrict R T hR hT)
      (qcdBulkExpect_rectWilsonLoop_perimeter_lower hN hNf hW (hRc1.trans hR) (hRc1.trans hT)).2.1
  · intro L R T hR hT hRL hTL y₀ z₀
    have hPG := wilsonExpect4D_area_law_uniform (N := N) (by omega) hStr L R T (hRc1.trans hR) (hRc1.trans hT) hRL hTL y₀ z₀
    exact lt_of_le_of_lt hPG (lt_of_lt_of_le (hStrict R T hR hT)
      (qcdBulkExpect_rectWilsonLoop_perimeter_lower hN hNf hW (hRc1.trans hR) (hRc1.trans hT)).2.1)
  · intro L R T hR hT hRL hTL y₀ z₀ hsym
    have hPG := wilsonExpect4D_area_law_uniform (N := N) (by omega) hStr L R T (hRc1.trans hR) (hRc1.trans hT) hRL hTL y₀ z₀
    exact lt_of_le_of_lt hPG (lt_of_lt_of_le (hStrict R T hR hT)
      (qcdWilsonExpect_perimeter_lower hN hNf (hRc1.trans hR) (hRc1.trans hT) hRL hTL hsym hW).2)

/-- **Master Theorem: Fixed-Coupling Bare Wilson-Loop Perimeter Law & String Breaking in 4D `SU(N)`
(`N ≥ 3`) Dynamical Wilson-Fermion Lattice QCD (`∀ N_f ≥ 1`, Deep Strong-Coupling Regime):**
for ALL `N ≥ 3` and ALL `N_f ≥ 1`, there exists a SINGLE FIXED coupling pair `(β, κ)` lying in
`InBareWilsonPerimWindow N Nf β κ ∩ InCoupledQCDWindow N Nf β κ ∩ InStrongCouplingWindow β`
(strictly independent of `L, R, T`) and explicit `R, T`-independent constants `c₀ = N_f / (2 N) > 0`,
`μ_perim = -log κ > 0`, `R_c ≥ 1` such that:
1. For ALL `R, T ≥ 1`, the infinite-volume bulk `ℤ⁴` bare Wilson loop is real and obeys
   `c₀ * exp (-μ_perim * 2 (R + T)) ≤ (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re`;
2. For ALL `(y₀, z₀)`-symmetric 4D boxes `L` and ALL `1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`, the finite-volume
   bare Wilson loop is real and obeys the same perimeter lower bound uniformly in `L`;
3. At the EXACT SAME fixed `(β, κ)`, the pure-gauge `SU(N)` Wilson loop obeys the volume-uniform
   area-law upper bound `‖wilsonExpect4D N L R T ... β‖ ≤ exp (-suNCoupledStringTension β * (R * T))`;
4. For ALL `R, T ≥ R_c`, both the infinite-volume and finite-volume dynamical-quark bare Wilson loops
   STRICTLY EXCEED the pure-gauge `SU(N)` Wilson-loop bound. -/
theorem qcd_4d_fixed_coupling_bare_wilson_perimeter_and_string_breaking_master
    (N Nf : ℕ) (hN : 3 ≤ N) (hNf : 1 ≤ Nf) :
    ∃ β κ c₀ μ_perim : ℝ, ∃ R_c : ℕ,
      0 < β ∧ 0 < κ ∧ 0 < c₀ ∧ 0 < μ_perim ∧ 1 ≤ R_c ∧
      InBareWilsonPerimWindow N Nf β κ ∧ InCoupledQCDWindow N Nf β κ ∧ InStrongCouplingWindow β ∧
      (∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).im = 0 ∧
        c₀ * Real.exp (-μ_perim * ((2 * (R + T) : ℕ) : ℝ)) ≤
          (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)}, IsSymmYZ L y₀ z₀ →
        (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im = 0 ∧
        c₀ * Real.exp (-μ_perim * ((2 * (R + T) : ℕ) : ℝ)) ≤
          (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D N L R T hR hT y₀ z₀ β‖ ≤
          Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ))) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D N L R T hR hT y₀ z₀ β‖ <
          (qcdBulkExpect N Nf β κ (wilsonLoopObs N (rectClosedLoop 0 R T))).re) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)}, IsSymmYZ L y₀ z₀ →
        ‖wilsonExpect4D N L R T hR hT y₀ z₀ β‖ <
          (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re) := by
  obtain ⟨β, κ, hW⟩ := exists_inBareWilsonPerimWindow hN hNf
  have hSB := qcd_bareWilson_breaks_pureGauge_area_law hN hNf hW
  let c₀ := (Nf : ℝ) / (2 * (N : ℝ))
  let μ_perim := -Real.log κ
  let R_c := Nat.floor ((4 * μ_perim + max 0 (-Real.log c₀)) / suNCoupledStringTension β) + 1
  refine ⟨β, κ, c₀, μ_perim, R_c, hW.1, hW.2.1, hSB.2.2.2.1, hSB.2.2.1, hSB.1, hW, hSB.2.2.2.2.1, hSB.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro R T hR1 hT1
    have hB := qcdBulkExpect_rectWilsonLoop_perimeter_lower hN hNf hW hR1 hT1
    exact ⟨hB.1, hB.2.2⟩
  · intro L R T hR1 hT1 hR hT y₀ z₀ hsym
    have hF := qcdWilsonExpect_perimeter_lower hN hNf hR1 hT1 hR hT hsym hW
    have hexp : Real.exp (-μ_perim * ((2 * (R + T) : ℕ) : ℝ)) = κ ^ (2 * (R + T)) := by
      dsimp only [μ_perim]; rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hW.2.1]
    exact ⟨hF.1, by dsimp only [c₀]; rw [hexp]; exact hF.2⟩
  · intro L R T hR1 hT1 hR hT y₀ z₀
    exact wilsonExpect4D_area_law_uniform (N := N) (by omega) hSB.2.2.2.2.2.1 L R T hR1 hT1 hR hT y₀ z₀
  · exact hSB.2.2.2.2.2.2.2.1
  · exact hSB.2.2.2.2.2.2.2.2

/-- **`SU(3)`, `N_f = 2` (Physical Gauge Group & Flavor Count) Fixed-Coupling Bare Wilson-Loop
Perimeter Law & String Breaking Benchmark:** witnesses a single fixed `(β, κ)` inside
`InBareWilsonPerimWindow 3 2 β κ ∩ InCoupledQCDWindow 3 2 β κ ∩ InStrongCouplingWindow β`
(an extreme deep strong-coupling, heavy-quark window forcing `κ ≲ 2⁻¹⁷⁵` and `β ≲ 2⁻⁸⁷⁹`, far
from any continuum scaling regime) where the bare `R × T` Wilson loop obeys the fixed-coupling
perimeter law for all `R, T ≥ 1` and strictly beats the pure-gauge `SU(3)` area law at the exact
same fixed `β` for all `R, T ≥ R_c`. -/
theorem su3_nf2_fixed_coupling_bare_wilson_string_breaking_benchmark :
    ∃ β κ c₀ μ_perim : ℝ, ∃ R_c : ℕ,
      0 < β ∧ 0 < κ ∧ 0 < c₀ ∧ 0 < μ_perim ∧ 1 ≤ R_c ∧
      InBareWilsonPerimWindow 3 2 β κ ∧ InCoupledQCDWindow 3 2 β κ ∧ InStrongCouplingWindow β ∧
      (∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        (qcdBulkExpect 3 2 β κ (wilsonLoopObs 3 (rectClosedLoop 0 R T))).im = 0 ∧
        c₀ * Real.exp (-μ_perim * ((2 * (R + T) : ℕ) : ℝ)) ≤
          (qcdBulkExpect 3 2 β κ (wilsonLoopObs 3 (rectClosedLoop 0 R T))).re) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D 3 L R T hR hT y₀ z₀ β‖ <
          (qcdBulkExpect 3 2 β κ (wilsonLoopObs 3 (rectClosedLoop 0 R T))).re) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), R_c ≤ R → R_c ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
        {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)}, IsSymmYZ L y₀ z₀ →
        ‖wilsonExpect4D 3 L R T hR hT y₀ z₀ β‖ <
          (qcdWilsonExpect 3 2 L R T hR hT y₀ z₀ β κ).re) := by
  obtain ⟨β, κ, c₀, μ_perim, R_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, h12, h13⟩ :=
    qcd_4d_fixed_coupling_bare_wilson_perimeter_and_string_breaking_master 3 2 (by omega) (by omega)
  exact ⟨β, κ, c₀, μ_perim, R_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13⟩

end BareWilsonStringBreaking

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
