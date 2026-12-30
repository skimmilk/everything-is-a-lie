/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsBCAndDLR
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.Z2ConnectedDecayAndGap
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2OSHilbert
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4BulkLimit

/-!
# Small-`β` Boundary-Condition Independence, Periodic Torus Limit & DLR Uniqueness for 4D Pure `ℤ₂` Wilson LGT

Establishes boundary-condition independence, periodic 4-torus convergence, and Dobrushin–Lanford–Ruelle
(DLR) uniqueness (at most one infinite-volume DLR Gibbs state) on ALL bounded continuous local link
observables `F : LocalLinkObsG (ZMod 2)` (both gauge-invariant Wilson loops and non-gauge-invariant
local link observables) throughout the explicit strong-coupling window
`Z2GapWindow β := 0 < β ∧ 84 * (2 ^ 20 * Real.exp 3 * Real.tanh β) ≤ 1`:

1. `z2_smallBeta_fixedBC_exp_decay`: for EVERY `E_bdry ⊆ boxBoundaryLinks L`, EVERY prescribed
   boundary configuration `U_bdry` (covering cold/`+1` BC `U_bdry = 0` and all fixed BCs), and
   EVERY `F : LocalLinkObsG (ZMod 2)` with margin `≥ d`,
   `|z2LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - z2LocalBoxExpectFree lo L β F| ≤
     F.bound * bcDiffPrefactor F.supp.card * exp (-d)`.
2. `z2_smallBeta_bc_independence` & `z2_smallBeta_wilson_bc_independence`: along ANY box
   exhaustion and ANY sequence of boundary configurations, expectations converge to
   `z2LocalInfExpect β F` (matching `z2BulkWilson β J` on every finite mod-2 1-chain `J`).
3. `z2_smallBeta_torus_exp_decay` & `z2_smallBeta_torus_convergence`: periodic `T⁴(L_k)`
   expectations converge exponentially to `z2LocalInfExpect β F` (`= z2BulkWilson β J` on loops).
4. `z2_smallBeta_unique_dlr_gibbs_state`: every probability measure `ν` on `LinkZ4 → ZMod 2`
   satisfying the finite-box DLR equations agrees with `z2LocalInfExpect β F` on every local link
   observable `F` (at most one infinite-volume DLR Gibbs state).
5. Non-vacuous witnesses for single plaquette (`1 × 1`) and general `R × T` loops at `β = 1 / 2^50`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

section Z2BC

local instance instTopZMod2BC : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2BC : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2BC : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- 4-link plaquette perturbation function `φ(u₁, u₂, u₃, u₄) = tanh β * z2Spin (u₁ + u₂ + u₃ + u₄)`. -/
def z2PlaqPhi (β : ℝ) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 → ℝ :=
  fun ⟨u₁, u₂, u₃, u₄⟩ => Real.tanh β * z2Spin (u₁ + u₂ + u₃ + u₄)

lemma abs_z2PlaqPhi_le {β : ℝ} (hβ : 0 ≤ β) (x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    |z2PlaqPhi β x| ≤ Real.tanh β := by
  rcases x with ⟨u₁, u₂, u₃, u₄⟩
  unfold z2PlaqPhi; rw [abs_mul, abs_of_nonneg (tanh_nonneg hβ)]
  rcases z2_cases (u₁ + u₂ + u₃ + u₄) with h | h <;> simp [z2Spin, h]

lemma boxPlaqPerturbOf_z2PlaqPhi_eq {L : Fin 4 → ℕ} (β : ℝ) :
    boxPlaqPerturbOf (z2PlaqPhi β) (L := L) = z2PlaqPerturb β := by
  funext p U
  unfold boxPlaqPerturbOf z2PlaqPhi z2PlaqPerturb plaqZ2_4D
  dsimp only; congr 2
  have h4 := SU2D4Coupled.plaq4DEdges_eq_four p
  have hC := SU2D4Coupled.card_plaq4DEdges p
  rw [h4] at hC ⊢
  set e1 := SU2D4Coupled.plaqEdge1 p; set e2 := SU2D4Coupled.plaqEdge2 p
  set e3 := SU2D4Coupled.plaqEdge3 p; set e4 := SU2D4Coupled.plaqEdge4 p
  have hCard3 : ∀ (a b c : Link4D L), ({a, b, c} : Finset _).card ≤ 3 := fun a b c =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have h12 : e1 ≠ e2 := fun h => by
    rw [h] at hC; have hS : ({e2, e2, e3, e4} : Finset _) = {e2, e3, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e2 e3 e4]
  have h13 : e1 ≠ e3 := fun h => by
    rw [h] at hC; have hS : ({e3, e2, e3, e4} : Finset _) = {e2, e3, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e2 e3 e4]
  have h14 : e1 ≠ e4 := fun h => by
    rw [h] at hC; have hS : ({e4, e2, e3, e4} : Finset _) = {e2, e3, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e2 e3 e4]
  have h23 : e2 ≠ e3 := fun h => by
    rw [h] at hC; have hS : ({e1, e3, e3, e4} : Finset _) = {e1, e3, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e1 e3 e4]
  have h24 : e2 ≠ e4 := fun h => by
    rw [h] at hC; have hS : ({e1, e4, e3, e4} : Finset _) = {e1, e3, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e1 e3 e4]
  have h34 : e3 ≠ e4 := fun h => by
    rw [h] at hC; have hS : ({e1, e2, e4, e4} : Finset _) = {e1, e2, e4} := by ext x; simp
    rw [hS] at hC; linarith [hCard3 e1 e2 e4]
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]; ring

/-- Free-BC, fixed-BC, Gibbs kernel, periodic 4-torus, and infinite-volume expectations for 4D
pure `ℤ₂` Wilson LGT on arbitrary `F : LocalLinkObsG (ZMod 2)`. -/
def z2LocalBoxExpectFree (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  localBoxExpectFree μZ2 (z2PlaqPhi β) 0 lo L F

def z2LocalBoxExpectBC (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (β : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  localBoxExpectBC μZ2 (z2PlaqPhi β) lo L E_bdry U_bdry ω_ext F

def z2GibbsKernel (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : LocalLinkObsG (ZMod 2))
    (ω : LinkZ4 → ZMod 2) : ℝ :=
  localGibbsKernel μZ2 (z2PlaqPhi β) lo L F ω

def z2LocalTorusExpect (L : ℕ) [NeZero L] (β : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  localTorusExpect μZ2 (z2PlaqPhi β) L F

def z2LocalInfExpect (β : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  localInfExpect μZ2 (z2PlaqPhi β) 0 F

/-- Wilson-loop local link observable `W_J(ω) = ∏_{e ∈ supp J} z2Spin (ω e)` for any `J : ChainZ2Z4`. -/
def z2WilsonLoopObs (J : ChainZ2Z4) : LocalLinkObsG (ZMod 2) where
  fn ω := ∏ e ∈ J.support, z2Spin (ω e)
  supp := J.support
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound ω := by
    rw [Finset.abs_prod]
    calc ∏ e ∈ J.support, |z2Spin (ω e)| ≤ ∏ _e ∈ J.support, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e _ => by
            rcases z2_cases (ω e) with h | h <;> simp [z2Spin, h]
      _ = 1 := by simp
  dep ω₁ ω₂ h := Finset.prod_congr rfl fun e he => congrArg z2Spin (h e he)
  cont := continuous_finsetProd J.support fun e _ =>
    (continuous_of_discreteTopology (f := z2Spin)).comp (continuous_apply e)

lemma z2LocalBoxExpectFree_wilsonLoop_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ChainZ2Z4}
    (hIn : ChainInBoxZ2 lo L J) (β : ℝ) :
    z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J) = z2ChainBoxExpect lo L J β := by
  rw [z2ChainBoxExpect_eq_ppExpect hIn β]
  unfold z2LocalBoxExpectFree localBoxExpectFree
  rw [boxPlaqPerturbOf_z2PlaqPhi_eq β]
  change ppExpect μZ2 (z2PlaqPerturb β) (fun U => (z2WilsonLoopObs J).fn (extendBoxG lo U fun _ => 0)) = _
  congr 1; funext U
  dsimp only [z2WilsonLoopObs]; unfold FradkinShenkerZ2.spinProd
  refine (Finset.prod_bij (fun e _ => shiftedEmbedLink4D lo e)
    (fun e he => Finsupp.mem_support_iff.mpr (by rw [(Finset.mem_filter.mp he).2]; decide))
    (fun _ _ _ _ h => (shiftedEmbedLink4D lo).injective h)
    (fun x hx => ?_)
    (fun e _ => by rw [extendBoxG_apply_emb])).symm
  have hxIn := hIn x hx
  rcases x with ⟨μ, w⟩
  have hCoord : ∀ ρ : Fin 4, lo ρ ≤ w ρ ∧ w ρ + (if ρ = μ then 1 else 0) ≤ lo ρ + (L ρ : ℤ) := hxIn
  let v : Site4D L := fun ρ => ⟨(w ρ - lo ρ).toNat, by have := hCoord ρ; split_ifs at this <;> omega⟩
  have hLt : (v μ).val < L μ := by have := hCoord μ; simp only [↓reduceIte] at this; dsimp only [v]; omega
  let e : Link4D L := ⟨μ, ⟨v, hLt⟩⟩
  have he : shiftedEmbedLink4D lo e = (μ, w) := by
    apply Prod.ext; (rfl); funext ρ
    simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, e, v]
    have := hCoord ρ; split_ifs at this <;> omega
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
  rw [he]; exact (z2_cases (J (μ, w))).resolve_left (Finsupp.mem_support_iff.mp hx)

lemma z2LocalInfExpect_wilsonLoop_eq {β : ℝ} (hW : Z2GapWindow β) (J : ClosedChainZ2) :
    z2LocalInfExpect β (z2WilsonLoopObs J.1) = z2BulkWilson β J := by
  have h1 := tendsto_z2ChainBoxExpect_centeredBox J hW.1.le
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun ρ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp only [centeredBox]; omega⟩,
     fun ρ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp only [centeredBox]; omega⟩⟩
  have h2 := tendsto_localBoxExpectFree_arbitrary_exhaustion μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hCentExh (z2WilsonLoopObs J.1)
  have hEqEv : (fun n => localBoxExpectFree μZ2 (z2PlaqPhi β) 0 (centeredBox n).lo (centeredBox n).L (z2WilsonLoopObs J.1)) =ᶠ[atTop]
      (fun n => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β) := by
    filter_upwards [eventually_boxLinkMargin hCentExh J.1.support 0] with n hM
    have hIn : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L J.1 := fun e he ρ => by
      have := hM e he ρ; split_ifs <;> omega
    exact z2LocalBoxExpectFree_wilsonLoop_eq hIn β
  exact tendsto_nhds_unique h2 (h1.congr' hEqEv.symm)

/-! ### 2. Headline Small-`β` BC Independence, Periodic Torus & Unique DLR Gibbs State Theorems -/

/-- **4D Pure `ℤ₂` Uniform Fixed-BC Exponential Decay:**
Throughout `Z2GapWindow β`, uniformly over ALL boundary subsets `E_bdry ⊆ boxBoundaryLinks L`
and ALL boundary configurations `U_bdry` (including cold BC `U_bdry = 0`), for every local link
observable `F : LocalLinkObsG (ZMod 2)` with margin `≥ d`:
`|z2LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - z2LocalBoxExpectFree lo L β F| ≤
  F.bound * bcDiffPrefactor F.supp.card * exp (-d)`. -/
theorem z2_smallBeta_fixedBC_exp_decay {β : ℝ} (hW : Z2GapWindow β)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (F : LocalLinkObsG (ZMod 2)) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp d) :
    |z2LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - z2LocalBoxExpectFree lo L β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localBoxExpectBC_diff_free_le μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hEsub U_bdry ω_ext F hM

/-- **4D Pure `ℤ₂` Boundary-Condition Independence (All Local Link Observables):**
Along ANY box exhaustion and ANY boundary configuration sequence (free, cold `+1`, or arbitrary
fixed BCs), `z2LocalBoxExpectBC` converges to `z2LocalInfExpect β F`. -/
theorem z2_smallBeta_bc_independence {β : ℝ} (hW : Z2GapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Z2Config4D (L k)) (ω_ext : ℕ → LinkZ4 → ZMod 2) (F : LocalLinkObsG (ZMod 2)) :
    Tendsto (fun k : ℕ => z2LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β F)
      atTop (𝓝 (z2LocalInfExpect β F)) :=
  tendsto_localBoxExpectBC_arbitrary_exhaustion μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hExh E_bdry hEsub U_bdry ω_ext F

/-- Specialization of `z2_smallBeta_bc_independence` to Wilson loops: converges to `z2BulkWilson β J`. -/
theorem z2_smallBeta_wilson_bc_independence {β : ℝ} (hW : Z2GapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Z2Config4D (L k)) (ω_ext : ℕ → LinkZ4 → ZMod 2) (J : ClosedChainZ2) :
    Tendsto (fun k : ℕ => z2LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
  rw [← z2LocalInfExpect_wilsonLoop_eq hW J]
  exact z2_smallBeta_bc_independence hW hExh E_bdry hEsub U_bdry ω_ext (z2WilsonLoopObs J.1)

/-- **4D Pure `ℤ₂` Periodic 4-Torus `T⁴(L)` Exponential Comparison & Convergence.** -/
theorem z2_smallBeta_torus_exp_decay {β : ℝ} (hW : Z2GapWindow β)
    {L : ℕ} [NeZero L] (hL : 4 ≤ L) (F : LocalLinkObsG (ZMod 2)) {d : ℕ}
    (hM : BoxLinkMargin (torusCenterLo L) (torusInnerBoxL L) F.supp d) :
    |z2LocalTorusExpect L β F - z2LocalBoxExpectFree (torusCenterLo L) (torusInnerBoxL L) β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localTorusExpect_diff_free_le μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hL F hM

theorem z2_smallBeta_torus_convergence {β : ℝ} (hW : Z2GapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (F : LocalLinkObsG (ZMod 2)) :
    Tendsto (fun k : ℕ => z2LocalTorusExpect (L k) β F) atTop (𝓝 (z2LocalInfExpect β F)) :=
  tendsto_localTorusExpect μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hL F

theorem z2_smallBeta_wilson_torus_convergence {β : ℝ} (hW : Z2GapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (J : ClosedChainZ2) :
    Tendsto (fun k : ℕ => z2LocalTorusExpect (L k) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
  rw [← z2LocalInfExpect_wilsonLoop_eq hW J]
  exact z2_smallBeta_torus_convergence hW hL (z2WilsonLoopObs J.1)

/-- **4D Pure `ℤ₂` DLR Uniqueness (At Most One Infinite-Volume DLR Gibbs State) in `Z2GapWindow β`:**
Every probability measure `ν` on `LinkZ4 → ZMod 2` satisfying the finite-box DLR equation
`∫ ω, F.fn ω ∂ν = ∫ ω, z2GibbsKernel (lo k) (L k) β F ω ∂ν` along a box exhaustion obeys
`∫ ω, F.fn ω ∂ν = z2LocalInfExpect β F` for EVERY local link observable `F : LocalLinkObsG (ZMod 2)`
(gauge-invariant or non-gauge-invariant), and `= z2BulkWilson β J` on every Wilson loop `J`. -/
theorem z2_smallBeta_unique_dlr_gibbs_state {β : ℝ} (hW : Z2GapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν : Measure (LinkZ4 → ZMod 2)) [IsProbabilityMeasure ν]
    (F : LocalLinkObsG (ZMod 2))
    (hDLR : ∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, z2GibbsKernel (lo k) (L k) β F ω ∂ν) :
    ∫ ω, F.fn ω ∂ν = z2LocalInfExpect β F :=
  dlr_unique_gibbs_state_of_localPlaq μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (tanh_nonneg hW.1.le)
    (abs_z2PlaqPhi_le hW.1.le) hW.2 hExh ν F hDLR

/-! ### 3. Concrete Non-Vacuous Witnesses (Single Plaquette & `R × T` Loop at `β = 1 / 2^50`) -/

/-- Non-vacuous witness for 4D pure `ℤ₂`: at `β = 1 / 2^50 ∈ Z2GapWindow`, for EVERY `R, T ≥ 1`
(including single plaquette `R = T = 1`), the infinite-volume bulk expectation is strictly positive
(`0 < z2BulkWilson β (rectChainZ2 0 R T)`) while fixed-BC and periodic-torus expectations converge
to it with explicit uniform exponential boundary-difference decay. -/
theorem z2_bc_indep_witness_rect {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    let β : ℝ := 1 / (2 : ℝ) ^ 50
    let J := rectChainZ2 0 R T
    Z2GapWindow β ∧
    0 < z2BulkWilson β J ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : Z2Config4D L) (d : ℕ),
      BoxLinkMargin lo L J.1.support d →
      |z2LocalBoxExpectBC lo L (boxBoundaryLinks L) U_bdry 0 β (z2WilsonLoopObs J.1) -
        z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J.1)| ≤
        bcDiffPrefactor J.1.support.card * Real.exp (-(d : ℝ))) ∧
    Tendsto (fun n : ℕ => z2LocalTorusExpect (n + 4) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
  intro β J
  have hβPos : 0 < β := by positivity
  have htLe : Real.tanh β ≤ 2 * β := tanh_le_two_mul hβPos.le
  have ht0 : 0 ≤ Real.tanh β := tanh_nonneg hβPos.le
  have hW : Z2GapWindow β := by
    refine ⟨hβPos, ?_⟩
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he3 : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        _ = 27 := by norm_num
    have hMul : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh β) ≤
        84 * ((2 : ℝ) ^ 20 * 27 * (2 * β)) := by gcongr
    dsimp only [β] at hMul ⊢
    linarith [show (84 : ℝ) * ((2 : ℝ) ^ 20 * 27 * (2 * (1 / (2 : ℝ) ^ 50))) ≤ 1 by norm_num]
  have hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1 := by
    have hMul : (2 : ℝ) ^ 46 * Real.tanh β ≤ (2 : ℝ) ^ 46 * (2 * β) := by gcongr
    dsimp only [β] at hMul ⊢
    linarith [show (2 : ℝ) ^ 46 * (2 * (1 / (2 : ℝ) ^ 50)) < 1 by norm_num]
  have hPos : 0 < z2BulkWilson β J := by
    rw [z2BulkWilson_rect_eq_wilsonRectBulkLimit 0 R T hβPos.le]
    have hArea := (tendsto_wilsonRectBulk_centeredBox 0 R T hR hT hβPos hHighT).2
    exact lt_of_lt_of_le hArea.1 hArea.2.1
  have hSeq : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  refine ⟨hW, hPos, fun lo L U_bdry d hM => ?_,
    z2_smallBeta_wilson_torus_convergence hW (L := fun n => n + 4) hSeq J⟩
  simpa only [z2WilsonLoopObs, one_mul] using
    z2_smallBeta_fixedBC_exp_decay hW Finset.Subset.rfl U_bdry 0 (z2WilsonLoopObs J.1) hM

/-- Concrete single-plaquette (`1 × 1`) witness for 4D pure `ℤ₂`. -/
theorem z2_bc_indep_witness_single_plaq :
    let β : ℝ := 1 / (2 : ℝ) ^ 50
    let J := rectChainZ2 0 1 1
    Z2GapWindow β ∧
    0 < z2BulkWilson β J ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : Z2Config4D L) (d : ℕ),
      BoxLinkMargin lo L J.1.support d →
      |z2LocalBoxExpectBC lo L (boxBoundaryLinks L) U_bdry 0 β (z2WilsonLoopObs J.1) -
        z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J.1)| ≤
        bcDiffPrefactor J.1.support.card * Real.exp (-(d : ℝ))) ∧
    Tendsto (fun n : ℕ => z2LocalTorusExpect (n + 4) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) :=
  z2_bc_indep_witness_rect le_rfl le_rfl

end Z2BC

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
