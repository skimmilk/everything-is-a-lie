/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2WalshElitzur
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.GeneralLoopBoundsMaster

/-!
# Large-`β` 4D `ℤ₂` Zero-Frustration Boundary-Condition Independence for All Local Observables

Proves throughout the explicit deconfined polymer window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`
that for **EVERY** bounded local link observable `F : LocalLinkObsG (ZMod 2)` (both gauge-invariant
Wilson loops and non-gauge-invariant local observables), finite-volume expectations under the three
**zero-frustration boundary conditions**:

1. **Free boundary conditions** (`z2LocalBoxExpectFree`),
2. **Cold / fixed `+1` boundary conditions** (`z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β`),
3. **Periodic 4-torus `T⁴(L)` boundary conditions** (`z2LocalTorusExpect L β`), explicitly summing
   over **ALL** link configurations including **ALL** `2^4 = 16` flat holonomy sectors (`torusGaugeKer L`),

converge to the **EXACT SAME** infinite-volume expectation `z2LargeBetaInfExpect β F`.

### Critical Scope & Honesty Disclaimer
- Covers **zero-frustration boundary conditions only** (free, cold `+1`, and periodic `T⁴(L)`
  summing over all flat holonomy sectors).
- Does **NOT** prove uniqueness of the infinite-volume Gibbs state at large `β`.
- Arbitrary frustrated fixed boundary configurations (e.g., boundary values forcing a vortex sheet or
  nonzero mod-2 boundary flux through the box) are **NOT** covered.

Includes concrete non-vacuous witnesses at `β = 20`: single plaquette (`1 × 1`), `R × T` Wilson
loops, non-planar 6-link `bentCornerChainZ2`, and the non-gauge-invariant single-link observable.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

local instance instTopZMod2LBInd : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2LBInd : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2LBInd : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 3. All-Local-Observables Infinite-Volume Limit & Zero-Frustration BC Independence -/

/-- Infinite-volume large-`β` zero-frustration expectation for **every** local link observable
`F : LocalLinkObsG (ZMod 2)`: Walsh–Fourier sum over closed-loop modes weighted by `z2BulkWilson β`,
with all non-gauge-invariant modes vanishing identically by Elitzur's theorem. -/
def z2LargeBetaInfExpect (β : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  ∑ A ∈ F.supp.powerset,
    @dite _ (chainOfFinset A ∈ ClosedChainZ2) (Classical.propDecidable _)
      (fun h => walshCoeff F A * z2BulkWilson β ⟨chainOfFinset A, h⟩)
      (fun _ => 0)

lemma z2LargeBetaInfExpect_wilsonLoop (β : ℝ) (J : ClosedChainZ2) :
    z2LargeBetaInfExpect β (z2WilsonLoopObs J.1) = z2BulkWilson β J := by
  unfold z2LargeBetaInfExpect
  have hSupp : (z2WilsonLoopObs J.1).supp = J.1.support := rfl
  rw [hSupp, Finset.sum_eq_single J.1.support]
  · have hCl : chainOfFinset J.1.support ∈ ClosedChainZ2 := by rw [chainOfFinset_support_eq]; exact J.2
    rw [dif_pos hCl, walshCoeff_wilsonLoop J.1 Finset.Subset.rfl, if_pos rfl, one_mul]
    congr 1; exact Subtype.ext (chainOfFinset_support_eq J.1)
  · intro A hA hne; split_ifs
    · rw [walshCoeff_wilsonLoop J.1 (Finset.mem_powerset.mp hA), if_neg hne, zero_mul]
    · rfl
  · intro hNot; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNot

/-- **Linearity of Finite-Volume Expectations Under Walsh–Fourier Expansion:**
For any `F : LocalLinkObsG (ZMod 2)`, free-BC, cold-`+1`-BC, and periodic `T⁴(L)` expectations
decompose as finite linear combinations of `z2WilsonLoopObs (chainOfFinset A)`. -/
private lemma z2_expect_walsh_decomp (F : LocalLinkObsG (ZMod 2)) (β : ℝ) :
    (∀ lo L, z2LocalBoxExpectFree lo L β F =
      ∑ A ∈ F.supp.powerset, walshCoeff F A * z2LocalBoxExpectFree lo L β (z2WilsonLoopObs (chainOfFinset A))) ∧
    (∀ lo L, z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β F =
      ∑ A ∈ F.supp.powerset, walshCoeff F A *
        z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs (chainOfFinset A))) ∧
    (∀ (L : ℕ) [NeZero L], z2LocalTorusExpect L β F =
      ∑ A ∈ F.supp.powerset, walshCoeff F A * z2LocalTorusExpect L β (z2WilsonLoopObs (chainOfFinset A))) := by
  have hLinGL : ∀ {ℒ : PlaqLattice} (η : ℒ.Plaq → GLCfg ℒ (ZMod 2) → ℝ)
      (pull : GLCfg ℒ (ZMod 2) → LinkZ4 → ZMod 2),
      glExpect ℒ μZ2 η (fun U => F.fn (pull U)) =
        ∑ A ∈ F.supp.powerset, walshCoeff F A *
          glExpect ℒ μZ2 η (fun U => (z2WilsonLoopObs (chainOfFinset A)).fn (pull U)) := by
    intro ℒ η pull
    unfold glExpect
    have hExp : (fun U => F.fn (pull U) * glWeight ℒ η U) =
        fun U => ∑ A ∈ F.supp.powerset, walshCoeff F A *
          ((z2WilsonLoopObs (chainOfFinset A)).fn (pull U) * glWeight ℒ η U) := funext fun U => by
      rw [walsh_fourier_expansion F (pull U), Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ => by ring
    have _ : IsFiniteMeasure (μGLCfg ℒ μZ2) := by unfold μGLCfg; infer_instance
    rw [hExp, MeasureTheory.integral_finsetSum _ (fun A _ => Integrable.of_finite), Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [MeasureTheory.integral_const_mul, mul_div_assoc]
  exact ⟨fun lo L => hLinGL _ _, fun lo L => hLinGL _ _, fun L _ => hLinGL _ _⟩

/-- **Large-`β` Zero-Frustration Boundary-Condition Independence for ALL Local Observables:**
Throughout the explicit deconfined polymer window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, for
**EVERY** bounded local link observable `F : LocalLinkObsG (ZMod 2)` (both gauge-invariant Wilson
loops and non-gauge-invariant observables), EVERY box exhaustion `IsBoxExhaustion lo L`, and EVERY
torus size sequence `L_T k → ∞`:
1. Free-BC expectations converge to `z2LargeBetaInfExpect β F`,
2. Cold-`+1`-BC expectations converge to `z2LargeBetaInfExpect β F`,
3. Periodic 4-torus `T⁴(L_T k)` expectations (summing over **ALL** configurations including **ALL**
   `2^4 = 16` flat holonomy sectors) converge to `z2LargeBetaInfExpect β F`.

**Scope note:** Covers zero-frustration BCs only; does NOT prove uniqueness of the Gibbs state at
large `β` and does NOT cover frustrated boundary conditions forcing a vortex sheet through the box. -/
theorem z2_largeBeta_all_local_obs_zero_frustration_bc_indep {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    {L_T : ℕ → ℕ} [∀ k, NeZero (L_T k)] (hLT : Tendsto L_T atTop atTop)
    (F : LocalLinkObsG (ZMod 2)) :
    Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) β F) atTop (𝓝 (z2LargeBetaInfExpect β F)) ∧
    Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 β F)
      atTop (𝓝 (z2LargeBetaInfExpect β F)) ∧
    Tendsto (fun k => z2LocalTorusExpect (L_T k) β F) atTop (𝓝 (z2LargeBetaInfExpect β F)) := by
  obtain ⟨hDecFree, hDecCold, hDecTor⟩ := z2_expect_walsh_decomp F β
  have hEvMarg : ∀ {lo' : ℕ → SiteZ4} {L' : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo' L' →
      ∀ A ∈ F.supp.powerset, ∀ᶠ k in atTop,
        ∀ e ∈ A, ∀ ρ : Fin 4, lo' k ρ + 2 ≤ e.2 ρ ∧ e.2 ρ + 3 ≤ lo' k ρ + (L' k ρ : ℤ) := fun {lo' L'} hE A _ => by
    let M : ℕ := A.sup fun e => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
      max (-e.2 ρ).toNat (e.2 ρ + 3).toNat
    have hLo := fun ρ => (tendsto_atBot.mp (hE.1 ρ)) (-((M : ℤ) + 3))
    have hHi := fun ρ => (tendsto_atTop.mp (hE.2 ρ)) ((M : ℤ) + 4)
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with
      k l0 l1 l2 l3 u0 u1 u2 u3 e heA ρ
    have hB : max (-e.2 ρ).toNat (e.2 ρ + 3).toNat ≤ M :=
      (Finset.le_sup (f := fun σ : Fin 4 => max (-e.2 σ).toNat (e.2 σ + 3).toNat) (Finset.mem_univ ρ)).trans
        (Finset.le_sup (f := fun f : LinkZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
          max (-f.2 σ).toNat (f.2 σ + 3).toNat) heA)
    fin_cases ρ <;> (dsimp only at hB ⊢; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hB ⊢; omega)
  have hTorusExh : IsBoxExhaustion (fun k => torusCenterLo (L_T k)) (fun k => torusInnerBoxL (L_T k)) := by
    refine ⟨fun ρ => tendsto_atBot.mpr fun b => ?_, fun ρ => tendsto_atTop.mpr fun b => ?_⟩
    · filter_upwards [tendsto_atTop.mp hLT (2 * (-b).toNat + 2)] with k hk; simp only [torusCenterLo]; omega
    · filter_upwards [tendsto_atTop.mp hLT (2 * b.toNat + 6)] with k hk; simp only [torusCenterLo, torusInnerBoxL]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hDecFree]; unfold z2LargeBetaInfExpect
    refine tendsto_finsetSum _ fun A hA => ?_
    by_cases hCl : chainOfFinset A ∈ ClosedChainZ2
    · rw [dif_pos hCl]
      exact ((z2_largeBeta_free_and_coldBC_tendsto hLarge hExh ⟨chainOfFinset A, hCl⟩).1).const_mul _
    · rw [dif_neg hCl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hEvMarg hExh A hA] with k hk
      rw [(z2_elitzur_vanishing_box hCl hk β).1, mul_zero]
  · simp_rw [hDecCold]; unfold z2LargeBetaInfExpect
    refine tendsto_finsetSum _ fun A hA => ?_
    by_cases hCl : chainOfFinset A ∈ ClosedChainZ2
    · rw [dif_pos hCl]
      exact ((z2_largeBeta_free_and_coldBC_tendsto hLarge hExh ⟨chainOfFinset A, hCl⟩).2).const_mul _
    · rw [dif_neg hCl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hEvMarg hExh A hA] with k hk
      rw [(z2_elitzur_vanishing_box hCl hk β).2, mul_zero]
  · simp_rw [hDecTor]; unfold z2LargeBetaInfExpect
    refine tendsto_finsetSum _ fun A hA => ?_
    by_cases hCl : chainOfFinset A ∈ ClosedChainZ2
    · rw [dif_pos hCl]
      exact (z2_largeBeta_torus_tendsto hLarge hLT ⟨chainOfFinset A, hCl⟩).const_mul _
    · rw [dif_neg hCl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_atTop.mp hLT 6, hEvMarg hTorusExh A hA] with k hk6 hk
      rw [z2_elitzur_vanishing_torus hk6 hCl hk β, mul_zero]

/-! ### 4. Concrete Non-Vacuous Witnesses at `β = 20` -/

/-- Explicit numerical verification that `β = 20` lies strictly inside the deconfined polymer window
`(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`. -/
theorem z2_beta20_in_deconf_window : (2 : ℝ) ^ 34 * Real.exp (-2 * (20 : ℝ)) < 1 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hPow : (2 : ℝ) ^ 34 < Real.exp 40 := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (2 : ℝ) ^ 34 < (2.7 : ℝ) ^ 40 := by norm_num
      _ < Real.exp 1 ^ 40 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  rw [show -2 * (20 : ℝ) = -(40 : ℝ) by norm_num, Real.exp_neg]
  calc (2 : ℝ) ^ 34 * (Real.exp 40)⁻¹ < Real.exp 40 * (Real.exp 40)⁻¹ :=
        mul_lt_mul_of_pos_right hPow (inv_pos.mpr (Real.exp_pos 40))
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos 40).ne'

/-- Single-link non-gauge-invariant observable `F_link(ω) = z2Spin (ω (0, 0))`. -/
def z2SingleLinkObs : LocalLinkObsG (ZMod 2) :=
  z2WilsonLoopObs (Finsupp.single (0, 0) (1 : ZMod 2))

/-- **Concrete Non-Vacuous Large-`β` Witnesses at `β = 20`:**
1. Single plaquette (`1 × 1` loop): free, cold-`+1`, and periodic `T⁴(L)` BCs all converge to the
   strictly positive deconfined limit `0 < z2BulkWilson 20 (rectChainZ2 0 1 1)`.
2. General `R × T` Wilson loop (`1 ≤ R, 1 ≤ T`): all three BCs converge to `0 < z2BulkWilson 20 (rectChainZ2 0 R T)`.
3. Non-planar 6-link bent cube-corner loop `bentCornerChainZ2`: all three BCs converge to
   `0 < z2BulkWilson 20 bentCornerChainZ2`.
4. Non-gauge-invariant single-link observable `z2SingleLinkObs`: all three BCs converge to `0`. -/
theorem z2_largeBeta_witnesses_beta20
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    {L_T : ℕ → ℕ} [∀ k, NeZero (L_T k)] (hLT : Tendsto L_T atTop atTop) :
    (∀ R T : ℕ, 0 < z2BulkWilson 20 (rectChainZ2 0 R T) ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T))) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20
          (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T))) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T)))) ∧
    (0 < z2BulkWilson 20 bentCornerChainZ2 ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2)) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20
          (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2)) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2))) ∧
    (z2LargeBetaInfExpect 20 z2SingleLinkObs = 0 ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 z2SingleLinkObs) atTop (𝓝 0) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20 z2SingleLinkObs)
        atTop (𝓝 0) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 z2SingleLinkObs) atTop (𝓝 0)) := by
  have h20 := z2_beta20_in_deconf_window
  have hLoop : ∀ J : ClosedChainZ2, 0 < z2BulkWilson 20 J ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 (z2WilsonLoopObs J.1)) atTop (𝓝 (z2BulkWilson 20 J)) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20 (z2WilsonLoopObs J.1))
        atTop (𝓝 (z2BulkWilson 20 J)) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 (z2WilsonLoopObs J.1)) atTop (𝓝 (z2BulkWilson 20 J)) := fun J => by
    have hPos : 0 < z2BulkWilson 20 J := lt_of_lt_of_le (Real.exp_pos _) (z2BulkWilson_general_length_bound h20 J).1
    have hBC := z2_largeBeta_all_local_obs_zero_frustration_bc_indep h20 hExh hLT (z2WilsonLoopObs J.1)
    rw [z2LargeBetaInfExpect_wilsonLoop 20 J] at hBC
    exact ⟨hPos, hBC⟩
  have hSingleZero : z2LargeBetaInfExpect 20 z2SingleLinkObs = 0 := by
    unfold z2LargeBetaInfExpect z2SingleLinkObs
    have hNotCl : chainOfFinset (Finsupp.single ((0 : Fin 4), (0 : SiteZ4)) (1 : ZMod 2)).support ∉ ClosedChainZ2 := by
      rw [chainOfFinset_support_eq]; intro hCl
      have h0 := hCl (0 : SiteZ4)
      unfold divChainZ2 at h0
      have hFin : (∑ μ : Fin 4, ((Finsupp.single ((0 : Fin 4), (0 : SiteZ4)) (1 : ZMod 2)) (μ, unstepZ4 0 μ) +
          (Finsupp.single ((0 : Fin 4), (0 : SiteZ4)) (1 : ZMod 2)) (μ, 0))) = 1 := by
        rw [Fin.sum_univ_four]
        have hU0 : unstepZ4 (0 : SiteZ4) 0 ≠ (0 : SiteZ4) := fun h => by
          have := congrFun h 0; simp [unstepZ4] at this
        simp [hU0]
      rw [hFin] at h0; exact one_ne_zero h0
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hEq : A = (Finsupp.single ((0 : Fin 4), (0 : SiteZ4)) (1 : ZMod 2)).support
    · subst hEq; rw [dif_neg hNotCl]
    · split_ifs
      · rw [walshCoeff_wilsonLoop _ (Finset.mem_powerset.mp hA), if_neg hEq, zero_mul]
      · rfl
  have hLinkBC := z2_largeBeta_all_local_obs_zero_frustration_bc_indep h20 hExh hLT z2SingleLinkObs
  rw [hSingleZero] at hLinkBC
  exact ⟨fun R T => hLoop (rectChainZ2 0 R T), hLoop bentCornerChainZ2, hSingleZero, hLinkBC⟩

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC