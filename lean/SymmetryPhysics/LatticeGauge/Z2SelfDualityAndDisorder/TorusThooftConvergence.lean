/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.TorusCellBridge
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.Z2SmallBetaBCIndep

/-!
# Periodic 4-Torus `T⁴(L)` Convergence of Untwisted and `H²`-Twist-Summed 't Hooft Disorder Loops

Proves that along any sequence of periodic 4-tori `T⁴(L_k)` with `L_k → ∞`, **BOTH** the untwisted
periodic-torus 't Hooft disorder loop `thooftExpect_T4` and the `H²(T⁴; ℤ₂)`-twist-summed 't Hooft
disorder loop `thooftExpect_T4_twistSum` converge to the exact same infinite-volume dual bulk limit
`thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)` in both explicit phase
windows (explicitly tracking periodic `T⁴(L)` vs free / cold-`+1` boundary conditions on both sides):

1. **Small-`β` Window (`0 < β`, `2^34 * tanh β < 1`, containing the full confined window
   `2^46 * tanh β < 1`):** `dualBeta β` lies in the large-`β` deconfined polymer window
   `2^34 * exp(-2 * dualBeta β) < 1`; `thooftExpect_T4_twistSum` equals the dual periodic-torus
   Wilson loop on the nose, and untwisted `thooftExpect_T4` equals the `torusCocyclePolymers`
   ratio, differing by an exponentially small `O(exp(13 L^4 q^((L-3)/2)) - 1)` tail.
2. **Large-`β` Window (`2^34 * exp(-2β) < 1`, implying `Z2GapWindow (dualBeta β)`):**
   `thooftExpect_T4_twistSum` converges via small-`β` periodic-torus convergence at `dualBeta β`,
   while untwisted `thooftExpect_T4` differs from `thooftExpect_T4_twistSum` by at most
   `2 * (exp(2β))^|S₀| * (exp(13 L^4 (deconfTransRate β)^((L-3)/2)) - 1) → 0`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open Filter
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

noncomputable section

/-! ### 1. Dual Window Transfer & Exponential Torus Tail Decay -/

/-- Every `β` in the large-`β` deconfined window `2^34 * exp(-2β) < 1` is strictly positive and
maps under `dualBeta` into the small-`β` gap/DLR uniqueness window `Z2GapWindow (dualBeta β)`. -/
theorem z2GapWindow_dualBeta_of_largeBeta {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    0 < β ∧ Z2GapWindow (dualBeta β) := by
  have hβ : 0 < β := by
    by_contra hle; push Not at hle
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * β) := Real.one_le_exp (by linarith)
    nlinarith [show (2 : ℝ) ^ 34 ≥ 1 by norm_num]
  have hExp3 : Real.exp 3 ≤ 64 := by
    have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 4 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      _ = 64 := by norm_num
  have hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh (dualBeta β)) ≤ 1 := by
    rw [tanh_dualBeta hβ]
    have hPos : 0 < Real.exp (-2 * β) := Real.exp_pos _
    have hCoeff : 84 * ((2 : ℝ) ^ 20 * Real.exp 3) ≤ (2 : ℝ) ^ 34 := by
      have : (84 : ℝ) * ((2 : ℝ) ^ 20 * 64) ≤ (2 : ℝ) ^ 34 := by norm_num
      nlinarith
    nlinarith
  exact ⟨hβ, dualBeta_pos hβ, hSmall⟩

/-- Exponential decay of the periodic 4-torus large-cluster tail `exp(13 L^4 q^((L-3)/2)) - 1 → 0`. -/
lemma tendsto_torus_tail_zero {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun k =>
      Real.exp (13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2)) - 1)
      atTop (nhds 0) := by
  have ⟨_, hqLt, _, _, hqPos⟩ := deconf_window_bounds hLarge
  have hArgZero : Tendsto (fun n : ℕ => 13 * (n : ℝ) ^ 4 * (deconfTransRate β) ^ ((n - 3) / 2))
      atTop (nhds 0) := by
    have hGeom : Tendsto (fun n : ℕ => 3328 * ((1 / 16 : ℝ) ^ ((n - 3) / 2))) atTop (nhds 0) := by
      have hDivGrow : Tendsto (fun n : ℕ => (n - 3) / 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨2 * b + 3, fun n hn => by omega⟩
      have hBase : Tendsto (fun m : ℕ => (1 / 16 : ℝ) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero, Function.comp_apply] using (hBase.comp hDivGrow).const_mul 3328
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hGeom
    filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    set m : ℕ := (n - 3) / 2
    have hnLe : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show n ≤ 4 * m by omega)
    have hmLt : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hm4 : (m : ℝ) ^ 4 ≤ (16 : ℝ) ^ m := by
      calc (m : ℝ) ^ 4 ≤ ((2 : ℝ) ^ m) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmLt 4
        _ = ((2 : ℝ) ^ 4) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (16 : ℝ) ^ m := by norm_num
    have hqPow : (deconfTransRate β) ^ m ≤ (1 / 256 : ℝ) ^ m :=
      pow_le_pow_left₀ hqPos.le hqLt.le m
    calc 13 * (n : ℝ) ^ 4 * (deconfTransRate β) ^ m
        ≤ 13 * (4 * (m : ℝ)) ^ 4 * (1 / 256 : ℝ) ^ m := by
          refine mul_le_mul ?_ hqPow (pow_nonneg hqPos.le _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnLe 4) (by norm_num)
      _ = 3328 * ((m : ℝ) ^ 4 * (1 / 256 : ℝ) ^ m) := by ring
      _ ≤ 3328 * ((16 : ℝ) ^ m * (1 / 256 : ℝ) ^ m) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm4 (by positivity)) (by norm_num)
      _ = 3328 * (1 / 16 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hComp : Tendsto (fun k => 13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2))
      atTop (nhds 0) := hArgZero.comp hL
  simpa only [Real.exp_zero, sub_self, Function.comp_apply] using
    ((Real.continuous_exp.tendsto 0).comp hComp).sub_const 1

/-- Any finite plaquette surface `S₀ : Finset PlaqZ4` eventually sits inside the embedded interior
box `[torusCenterLo (L k), torusCenterLo (L k) + torusInnerBoxL (L k)]` of `T⁴(L_k)`. -/
lemma eventually_sub_torusInnerBox (S₀ : Finset PlaqZ4) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    ∀ᶠ k in atTop, 6 ≤ L k ∧ S₀ ⊆ shiftedBoxPlaqs (torusCenterLo (L k)) (torusInnerBoxL (L k)) := by
  let M : ℕ := S₀.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-p.2 ρ).toNat (p.2 ρ + 1).toNat
  filter_upwards [tendsto_atTop.mp hL (2 * M + 10)] with k hk
  refine ⟨by omega, fun p hp => mem_shiftedBoxPlaqs_iff.mpr fun ρ => ?_⟩
  have hB : max (-p.2 ρ).toNat (p.2 ρ + 1).toNat ≤ M :=
    (Finset.le_sup (f := fun σ => max (-p.2 σ).toNat (p.2 σ + 1).toNat) (Finset.mem_univ ρ)).trans
      (Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
        max (-q.2 σ).toNat (q.2 σ + 1).toNat) hp)
  unfold plaqLoZ4 plaqHiZ4 torusCenterLo torusInnerBoxL
  split_ifs <;> omega

/-! ### 2. Small-`β` Periodic `T⁴(L)` Convergence of Untwisted & Twist-Summed 't Hooft Loops -/

/-- **Small-`β` Periodic `T⁴(L)` 't Hooft Disorder-Loop Convergence (`0 < β`, `2^34 * tanh β < 1`):**
for EVERY finite surface `S₀ : Finset PlaqZ4` and EVERY `L k → ∞`, BOTH the untwisted periodic-torus
't Hooft disorder loop `thooftExpect_T4` AND the `H²(T⁴; ℤ₂)`-twist-summed 't Hooft disorder loop
`thooftExpect_T4_twistSum` converge to `thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)`. -/
theorem tendsto_torus_thooft_smallBeta {β : ℝ} (hβ : 0 < β)
    (hSmall : (2 : ℝ) ^ 34 * Real.tanh β < 1)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (S₀ : Finset PlaqZ4) :
    Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)))
      atTop (nhds (thooftBulkLimit β S₀)) ∧
    Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)))
      atTop (nhds (thooftBulkLimit β S₀)) := by
  have hLargeDual : (2 : ℝ) ^ 34 * Real.exp (-2 * dualBeta β) < 1 := by
    rwa [exp_neg_two_mul_dualBeta hβ]
  have hDualLim : thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀) :=
    (tendsto_thooftExpectColdBox_and_duality S₀ hβ).2
  have hWLim := z2_largeBeta_torus_tendsto hLargeDual hL (boundaryChainZ2 S₀)
  have hTwLim : Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β
      (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀))) atTop (nhds (thooftBulkLimit β S₀)) := by
    rw [hDualLim]
    refine hWLim.congr' ?_
    filter_upwards [eventually_sub_torusInnerBox S₀ hL] with k ⟨hk6, hSub⟩
    exact (thooftExpect_T4_twistSum_eq_z2LocalTorusExpect (by omega) hSub hβ).symm
  have hDiffZero : Tendsto (fun k =>
      thooftExpect_T4 (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)) -
      z2LocalTorusExpect (L k) (dualBeta β) (z2WilsonLoopObs (boundaryChainZ2 S₀).1))
      atTop (nhds 0) := by
    have hBoundZero : Tendsto (fun k =>
        3 * (Real.exp (13 * (L k : ℝ) ^ 4 * (deconfTransRate (dualBeta β)) ^ ((L k - 3) / 2)) - 1))
        atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_torus_tail_zero hLargeDual hL).const_mul 3
    refine squeeze_zero_norm' ?_ hBoundZero
    filter_upwards [eventually_sub_torusInnerBox S₀ hL] with k ⟨hk6, hSub⟩
    rw [Real.norm_eq_abs, abs_sub_comm,
      z2LocalTorusExpect_eq_im_ratio (by omega) hSub (fun e => (boundaryChainZ2_apply S₀ e).symm) (dualBeta β),
      thooftExpect_T4_eq_polymerZR_ratio (by omega) S₀ hβ]
    exact torus_im_ratio_diff_polymerZR_le hk6 hLargeDual (S₀.image (embZ4PlaqToTorus (L k)))
  have hUntwLim : Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β
      (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀))) atTop (nhds (thooftBulkLimit β S₀)) := by
    rw [hDualLim]
    simpa only [zero_add] using (hDiffZero.add hWLim).congr fun k => by ring
  exact ⟨hUntwLim, hTwLim⟩

/-! ### 3. Large-`β` Untwisted vs Twist-Summed Tail Bound & Periodic `T⁴(L)` Convergence -/

/-- Closed-cocycle vs coboundary partition ratio bound on `T⁴(L)` (`6 ≤ L`, `2^34 * exp(-2β) < 1`):
`Z_cl / Z_im ≤ exp (13 * L^4 * (deconfTransRate β)^((L - 3) / 2))`. -/
lemma torusClosedCocycles_div_torusImPlaqs_le {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    (∑ ω ∈ torusClosedCocycles L, (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card) ≤
      Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) := by
  set Λ_T := torusCocyclePolymers L
  set Λ_sm := Λ_T.filter fun γ => 2 * γ.plaqs.card + 4 ≤ L
  have hSubSm : Λ_sm ⊆ Λ_T := Finset.filter_subset _ _
  set z := torusLowTempActivity β
  let Ω_sm : Finset (Finset (TorusPlaq4D L)) :=
    (Λ_sm.powerset.filter (IsCompatible (incompatTorusCube L))).image (fun Γ => Γ.biUnion TorusCubeCluster.plaqs)
  have hΩSmSubIm : Ω_sm ⊆ torusImPlaqs L := fun ω hω => by
    rcases Finset.mem_image.mp hω with ⟨Γ, hΓ, rfl⟩
    rw [Finset.mem_filter] at hΓ; rcases hΓ with ⟨hSub, hComp⟩
    have hDisj : (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, torusSharesCube_refl L p⟩
    have hMem : ∀ Δ : Finset (TorusCubeCluster L), Δ ⊆ Λ_sm →
        (Δ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs →
        Δ.biUnion TorusCubeCluster.plaqs ∈ torusImPlaqs L := by
      intro Δ; induction Δ using Finset.induction_on with
      | empty => intro _ _; simpa using torusImPlaqs_empty L
      | insert γ Δ hγΔ ih =>
        intro hS hP
        have hγSm := hS (Finset.mem_insert_self _ _)
        have hD : Disjoint γ.plaqs (Δ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
        rw [Finset.biUnion_insert]
        exact torusImPlaqs_union_disjoint
          (mem_torusImPlaqs_of_small_cluster hL (Finset.mem_filter.mp hγSm).1 (Finset.mem_filter.mp hγSm).2)
          (ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
            (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)) hD
    exact hMem Γ (Finset.mem_powerset.mp hSub) hDisj
  have hZSm : (∑ ω ∈ Ω_sm, (Real.exp (-2 * β)) ^ ω.card) = polymerZR (incompatTorusCube L) z Λ_sm := by
    have hBiU : ∀ Γ ∈ Λ_sm.powerset.filter (IsCompatible (incompatTorusCube L)),
        (Real.exp (-2 * β)) ^ (Γ.biUnion TorusCubeCluster.plaqs).card = ∏ γ ∈ Γ, z γ := fun Γ hΓ => by
      rw [Finset.mem_filter] at hΓ
      have hP : (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
        Finset.disjoint_left.mpr fun p hp1 hp2 => hΓ.2 γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, torusSharesCube_refl L p⟩
      clear hΓ; induction Γ using Finset.induction_on with
      | empty => simp
      | insert γ Γ hγΓ ih =>
        have hDis : Disjoint γ.plaqs (Γ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
        rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, Finset.card_union_of_disjoint hDis, pow_add,
          ih (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)]; rfl
    unfold Ω_sm polymerZR
    rw [Finset.sum_image fun Γ₁ h₁ Γ₂ h₂ hEq => by
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; exact torusBiUnion_inj_of_compatible h₁.2 h₂.2 hEq]
    exact Finset.sum_congr rfl hBiU
  have hZT : (∑ ω ∈ torusClosedCocycles L, (Real.exp (-2 * β)) ^ ω.card) =
      polymerZR (incompatTorusCube L) z Λ_T :=
    torusClosedCocycles_sum_eq_polymerZR L (fun ω => (Real.exp (-2 * β)) ^ ω.card) (by simp)
      (fun A B hAB => by rw [Finset.card_union_of_disjoint hAB, pow_add])
  have hZSmLeIm : polymerZR (incompatTorusCube L) z Λ_sm ≤ ∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card := by
    rw [← hZSm]; exact Finset.sum_le_sum_of_subset_of_nonneg hΩSmSubIm fun _ _ _ => by positivity
  have hKP := (koteckyPreissDecayCond_torusLowTemp L hLarge (zR := z)
    (fun γ => abs_of_nonneg (by unfold z torusLowTempActivity; positivity))).toKoteckyPreissCond
  have hZSmPos := (polymerZR_pos_and_erase_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L) hKP Λ_sm hSubSm).1
  have hZTPos := (polymerZR_pos_and_erase_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L) hKP Λ_T Finset.Subset.rfl).1
  have hSdiffEq : Λ_T \ (Λ_T \ Λ_sm) = Λ_sm := by
    ext γ; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by tauto, fun h => ⟨hSubSm h, fun h' => h'.2 h⟩⟩
  have hLogLo := (polymerZR_sdiff_ratio_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L)
    hKP (T := Λ_T \ Λ_sm) Finset.sdiff_subset).1
  rw [hSdiffEq] at hLogLo
  have hBigSub : Λ_T \ Λ_sm ⊆ Λ_T.filter (fun γ => (L - 3) / 2 ≤ γ.plaqs.card) := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨h1, ?_⟩
    have hNot : ¬ (2 * γ.plaqs.card + 4 ≤ L) := fun h => h2 (Finset.mem_filter.mpr ⟨h1, h⟩)
    omega
  have hSumBig : ∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ) ≤
      13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2) := by
    calc ∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)
        = ∑ γ ∈ Λ_T \ Λ_sm, z γ * Real.exp (aTorusLow γ) := Finset.sum_congr rfl fun γ _ => by
          rw [abs_of_nonneg (by unfold z torusLowTempActivity; positivity)]
      _ ≤ ∑ γ ∈ Λ_T.filter (fun γ => (L - 3) / 2 ≤ γ.plaqs.card), z γ * Real.exp (aTorusLow γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hBigSub fun _ _ _ => by unfold z torusLowTempActivity; positivity
      _ ≤ 13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2) := sum_torusBigPolymers_le L hLarge ((L - 3) / 2)
  have hDivLe : polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm ≤
      Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) := by
    have h1 : Real.exp (-(∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ))) *
        polymerZR (incompatTorusCube L) z Λ_T ≤ polymerZR (incompatTorusCube L) z Λ_sm := by
      rwa [le_div_iff₀ hZTPos] at hLogLo
    have hInv : polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm ≤
        Real.exp (∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)) := by
      rw [div_le_iff₀ hZSmPos]
      calc polymerZR (incompatTorusCube L) z Λ_T
          = Real.exp (∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)) *
              (Real.exp (-(∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ))) *
                polymerZR (incompatTorusCube L) z Λ_T) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    exact hInv.trans (Real.exp_le_exp.mpr hSumBig)
  rw [hZT]
  exact (div_le_div_of_nonneg_left hZTPos.le hZSmPos hZSmLeIm).trans hDivLe

/-- **Large-`β` Untwisted vs `H²`-Twist-Summed 't Hooft Difference Bound on `T⁴(L)` (`6 ≤ L`, `2^34 * exp(-2β) < 1`):**
`|thooftExpect_T4 - thooftExpect_T4_twistSum| ≤ 2 * (exp(2β))^|S₀| * (exp(13 L^4 q^((L-3)/2)) - 1)`. -/
theorem thooftExpect_T4_diff_twistSum_le {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) (S₀ : C2 (isoTorus L)) :
    |thooftExpect_T4 (isoTorus L) β (hodge22 (isoTorus L) S₀) -
      thooftExpect_T4_twistSum (isoTorus L) β (hodge22 (isoTorus L) S₀)| ≤
      2 * (Real.exp (2 * β)) ^ (hammingWeight S₀) *
        (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) := by
  have hβ : 0 < β := (z2GapWindow_dualBeta_of_largeBeta hLarge).1
  rw [thooftExpect_T4_eq_im_symmDiff_ratio β (hodge22 (isoTorus L) S₀),
      thooftExpect_T4_twistSum_eq_closed_symmDiff_ratio (by omega) hβ S₀]
  set D_T := cochain2Support (hodge22 (isoTorus L) S₀)
  have hCardD : D_T.card = hammingWeight S₀ := by
    rw [card_cochain2Support, hammingWeight_hodge22]
  set f0 : Finset (TorusPlaq4D L) → ℝ := fun ω => (Real.exp (-2 * β)) ^ ω.card
  set fD : Finset (TorusPlaq4D L) → ℝ := fun ω => (Real.exp (-2 * β)) ^ (symmDiff ω D_T).card
  set Z_im := ∑ ω ∈ torusImPlaqs L, f0 ω
  set Z_cl := ∑ ω ∈ torusClosedCocycles L, f0 ω
  set N_im := ∑ ω ∈ torusImPlaqs L, fD ω
  set N_cl := ∑ ω ∈ torusClosedCocycles L, fD ω
  have hZimPos : 0 < Z_im :=
    Finset.sum_pos' (fun _ _ => by dsimp only [f0]; positivity)
      ⟨∅, torusImPlaqs_empty L, by simp [f0]⟩
  have hSub := torusImPlaqs_subset_closed L
  have hZimLeCl : Z_im ≤ Z_cl := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by dsimp only [f0]; positivity
  have hZclPos : 0 < Z_cl := lt_of_lt_of_le hZimPos hZimLeCl
  have hTermBound : ∀ ω : Finset (TorusPlaq4D L), fD ω ≤ (Real.exp (2 * β)) ^ D_T.card * f0 ω := fun ω => by
    have hSubU : ω ⊆ symmDiff ω D_T ∪ D_T := fun p hp => by
      by_cases hpD : p ∈ D_T
      · exact Finset.mem_union_right _ hpD
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hp, hpD⟩))
    have hCardLe : ω.card ≤ (symmDiff ω D_T).card + D_T.card :=
      (Finset.card_le_card hSubU).trans (Finset.card_union_le _ _)
    have hExpLe1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPowLe : (Real.exp (-2 * β)) ^ ((symmDiff ω D_T).card + D_T.card) ≤ (Real.exp (-2 * β)) ^ ω.card :=
      pow_le_pow_of_le_one (Real.exp_pos _).le hExpLe1 hCardLe
    have hCancel : (Real.exp (2 * β)) ^ D_T.card * (Real.exp (-2 * β)) ^ D_T.card = 1 := by
      rw [← mul_pow, ← Real.exp_add]; simp
    dsimp only [fD, f0]
    calc (Real.exp (-2 * β)) ^ (symmDiff ω D_T).card
        = ((Real.exp (2 * β)) ^ D_T.card * (Real.exp (-2 * β)) ^ D_T.card) *
            (Real.exp (-2 * β)) ^ (symmDiff ω D_T).card := by rw [hCancel, one_mul]
      _ = (Real.exp (2 * β)) ^ D_T.card *
            ((Real.exp (-2 * β)) ^ (symmDiff ω D_T).card * (Real.exp (-2 * β)) ^ D_T.card) := by ring
      _ = (Real.exp (2 * β)) ^ D_T.card * (Real.exp (-2 * β)) ^ ((symmDiff ω D_T).card + D_T.card) := by
          rw [pow_add]
      _ ≤ (Real.exp (2 * β)) ^ D_T.card * (Real.exp (-2 * β)) ^ ω.card :=
          mul_le_mul_of_nonneg_left hPowLe (by positivity)
  have hNclLe : N_cl ≤ (Real.exp (2 * β)) ^ D_T.card * Z_cl := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ω _ => hTermBound ω
  have hNclNN : 0 ≤ N_cl := Finset.sum_nonneg fun _ _ => by dsimp only [fD]; positivity
  have hNdiffLe : |N_im - N_cl| ≤ (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im) := by
    have hEqN : N_cl - N_im = ∑ ω ∈ torusClosedCocycles L \ torusImPlaqs L, fD ω := by
      dsimp only [N_cl, N_im]; rw [← Finset.sum_sdiff hSub]; ring
    have hEqZ : Z_cl - Z_im = ∑ ω ∈ torusClosedCocycles L \ torusImPlaqs L, f0 ω := by
      dsimp only [Z_cl, Z_im]; rw [← Finset.sum_sdiff hSub]; ring
    have hNN : 0 ≤ N_cl - N_im := by rw [hEqN]; exact Finset.sum_nonneg fun _ _ => by dsimp only [fD]; positivity
    rw [abs_sub_comm, abs_of_nonneg hNN, hEqN, hEqZ, Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => hTermBound ω
  have hAlg : N_im / Z_im - N_cl / Z_cl =
      ((N_im - N_cl) + (N_cl / Z_cl) * (Z_cl - Z_im)) / Z_im := by
    field_simp [hZimPos.ne', hZclPos.ne']; ring
  rw [hAlg, abs_div, abs_of_pos hZimPos, ← hCardD]
  have hRatLe : |N_cl / Z_cl| ≤ (Real.exp (2 * β)) ^ D_T.card := by
    rw [abs_of_nonneg (div_nonneg hNclNN hZclPos.le), div_le_iff₀ hZclPos]; exact hNclLe
  have hNumLe : |(N_im - N_cl) + (N_cl / Z_cl) * (Z_cl - Z_im)| ≤
      2 * (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im) := by
    calc |(N_im - N_cl) + (N_cl / Z_cl) * (Z_cl - Z_im)|
        ≤ |N_im - N_cl| + |N_cl / Z_cl| * |Z_cl - Z_im| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im) +
            (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hZimLeCl)]
          exact add_le_add hNdiffLe (mul_le_mul_of_nonneg_right hRatLe (sub_nonneg.mpr hZimLeCl))
      _ = 2 * (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im) := by ring
  calc |(N_im - N_cl) + (N_cl / Z_cl) * (Z_cl - Z_im)| / Z_im
      ≤ (2 * (Real.exp (2 * β)) ^ D_T.card * (Z_cl - Z_im)) / Z_im := div_le_div_of_nonneg_right hNumLe hZimPos.le
    _ = 2 * (Real.exp (2 * β)) ^ D_T.card * (Z_cl / Z_im - 1) := by field_simp [hZimPos.ne']
    _ ≤ 2 * (Real.exp (2 * β)) ^ D_T.card *
          (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (torusClosedCocycles_div_torusImPlaqs_le hL hLarge) 1) (by positivity)

/-- **Large-`β` Periodic `T⁴(L)` 't Hooft Disorder-Loop Convergence (`2^34 * exp(-2β) < 1`):**
for EVERY finite surface `S₀ : Finset PlaqZ4` and EVERY `L k → ∞`, BOTH the untwisted periodic-torus
't Hooft disorder loop `thooftExpect_T4` AND the `H²(T⁴; ℤ₂)`-twist-summed 't Hooft disorder loop
`thooftExpect_T4_twistSum` converge to `thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)`. -/
theorem tendsto_torus_thooft_largeBeta {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (S₀ : Finset PlaqZ4) :
    Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)))
      atTop (nhds (thooftBulkLimit β S₀)) ∧
    Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)))
      atTop (nhds (thooftBulkLimit β S₀)) := by
  have ⟨hβ, hGapDual⟩ := z2GapWindow_dualBeta_of_largeBeta hLarge
  have hDualLim : thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀) :=
    (tendsto_thooftExpectColdBox_and_duality S₀ hβ).2
  have hWLim := z2_smallBeta_wilson_torus_convergence hGapDual hL (boundaryChainZ2 S₀)
  have hTwLim : Tendsto (fun k => thooftExpect_T4_twistSum (isoTorus (L k)) β
      (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀))) atTop (nhds (thooftBulkLimit β S₀)) := by
    rw [hDualLim]
    refine hWLim.congr' ?_
    filter_upwards [eventually_sub_torusInnerBox S₀ hL] with k ⟨hk6, hSub⟩
    exact (thooftExpect_T4_twistSum_eq_z2LocalTorusExpect (by omega) hSub hβ).symm
  have hDiffZero : Tendsto (fun k =>
      thooftExpect_T4 (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)) -
      thooftExpect_T4_twistSum (isoTorus (L k)) β (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀)))
      atTop (nhds 0) := by
    have hBoundZero : Tendsto (fun k =>
        2 * (Real.exp (2 * β)) ^ S₀.card *
          (Real.exp (13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2)) - 1))
        atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_torus_tail_zero hLarge hL).const_mul (2 * (Real.exp (2 * β)) ^ S₀.card)
    refine squeeze_zero_norm' ?_ hBoundZero
    filter_upwards [eventually_sub_torusInnerBox S₀ hL] with k ⟨hk6, _⟩
    rw [Real.norm_eq_abs]
    have hHWLe : hammingWeight (embSurfToTorus (L k) S₀) ≤ S₀.card := by
      rw [← card_cochain2Support]
      have hSub : cochain2Support (embSurfToTorus (L k) S₀) ⊆ S₀.image (embZ4PlaqToTorus (L k)) := fun p hp => by
        have h1 := (Finset.mem_filter.mp hp).2
        unfold embSurfToTorus at h1
        rw [Equiv.apply_symm_apply] at h1
        by_contra hNot; rw [if_neg hNot] at h1; exact zero_ne_one h1
      exact (Finset.card_le_card hSub).trans Finset.card_image_le
    have hExpGe1 : (1 : ℝ) ≤ Real.exp (2 * β) := Real.one_le_exp (by linarith)
    have hPowMono : (Real.exp (2 * β)) ^ hammingWeight (embSurfToTorus (L k) S₀) ≤ (Real.exp (2 * β)) ^ S₀.card :=
      pow_le_pow_right₀ hExpGe1 hHWLe
    have hTailNN : 0 ≤ Real.exp (13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2)) - 1 := by
      have ⟨_, _, _, _, hqPos⟩ := deconf_window_bounds hLarge
      linarith [Real.one_le_exp (show (0 : ℝ) ≤ 13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2) by positivity)]
    exact (thooftExpect_T4_diff_twistSum_le hk6 hLarge (embSurfToTorus (L k) S₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowMono (by norm_num)) hTailNN)
  have hUntwLim : Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) β
      (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) S₀))) atTop (nhds (thooftBulkLimit β S₀)) := by
    simpa only [zero_add] using (hDiffZero.add hTwLim).congr fun k => by ring
  exact ⟨hUntwLim, hTwLim⟩

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
