/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaPolymer
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsBCAndDLR
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.PlaquettePerturbDecay

/-!
# Small-`β` Gauge-Invariant Local Expectations, Full BC Independence, DLR Uniqueness & Clustering

Across the entire small-`β` strip `StripSmallBeta := {(β, κ) | 0 ≤ β ∧ 2^36 * tanh β < 1 ∧ 0 ≤ κ}`
(for ALL Higgs couplings `κ ≥ 0`), instantiates the universal plaquette-perturbation cluster
expansion with the tilted single-link probability measure `μZ2Higgs κ` to prove:

1. **Thermodynamic Limit & Full Boundary-Condition Independence (`tendsto_ghExpectSmallBeta_free_bc_torus_and_dlr`):**
   For every bounded continuous local observable `F : LocalLinkObsG (ZMod 2)` (lifted to a
   gauge-invariant observable `localGaugeInvObsOfProca` on `(U, φ)`):
   - free-BC gauge-invariant expectations `expectGH4D_full ... → ghInfExpectSmallBeta β κ F`
     along EVERY box exhaustion `IsBoxExhaustion lo L`;
   - arbitrary fixed-BC expectations `expectProcaBC4D` (covering free, cold/`+1`, and ALL fixed
     boundary configurations `U_bdry`) converge to `ghInfExpectSmallBeta β κ F` along EVERY box
     exhaustion;
   - periodic 4-torus `T⁴(L_k)` expectations converge to `ghInfExpectSmallBeta β κ F`;
   - DLR uniqueness holds: every infinite-volume probability measure satisfying the finite-box
     DLR equations with `(μZ2Higgs κ, z2PlaqPhi β)` equals `ghInfExpectSmallBeta β κ` on all
     local observables.
2. **Uniform Exponential Clustering (`ghConnCorrSmallBeta_exp_decay`):**
   For every pair `A, B : LocalLinkObsG (ZMod 2)` and every `(β, κ) ∈ StripSmallBeta`,
   `|⟨A B⟩_∞ - ⟨A⟩_∞ ⟨B⟩_∞| ≤ A.bound * B.bound * multiPlaqGapPrefactor |supp A| |supp B| * exp (-linkSetDistZ4 (supp A) (supp B))`
   with uniform positive decay rate `m = 1`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2

noncomputable section

local instance instTopZMod2SBObs : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2SBObs : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2SBObs : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- The `StripSmallBeta` threshold `2^36 * tanh β < 1` implies the universal small-`β`
plaquette-perturbation convergence bound `84 * (2^20 * e^3 * tanh β) ≤ 1`. -/
lemma smallBeta_dlr_bound {β κ : ℝ} (hMem : (β, κ) ∈ StripSmallBeta) :
    84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh β) ≤ 1 := by
  have hβ0 : 0 ≤ β := hMem.1
  have hSmall : (2 : ℝ) ^ 36 * Real.tanh β < 1 := hMem.2.1
  have hTanh0 : 0 ≤ Real.tanh β := tanh_nonneg hβ0
  have he3 : Real.exp 3 ≤ 64 := by
    have h1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 3).trans (by norm_num)
  have hCoef : 84 * ((2 : ℝ) ^ 20 * Real.exp 3) ≤ (2 : ℝ) ^ 36 := by
    have : 84 * ((2 : ℝ) ^ 20 * Real.exp 3) ≤ 84 * ((2 : ℝ) ^ 20 * 64) := by nlinarith
    linarith [show (84 : ℝ) * ((2 : ℝ) ^ 20 * 64) ≤ (2 : ℝ) ^ 36 by norm_num]
  have hMul : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh β) ≤ (2 : ℝ) ^ 36 * Real.tanh β := by
    calc 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh β)
        = (84 * ((2 : ℝ) ^ 20 * Real.exp 3)) * Real.tanh β := by ring
      _ ≤ (2 : ℝ) ^ 36 * Real.tanh β := mul_le_mul_of_nonneg_right hCoef hTanh0
  exact hMul.trans hSmall.le

lemma abs_z2PlaqPhi_le {β : ℝ} (hβ : 0 ≤ β) (x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    |z2PlaqPhi β x| ≤ Real.tanh β := by
  unfold z2PlaqPhi
  rw [abs_mul, abs_of_nonneg (tanh_nonneg hβ)]
  rcases z2_cases (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) with h | h <;>
    simp [h, z2Spin_zero, z2Spin_one]

/-- Pointwise product of two bounded continuous local link observables. -/
def localLinkObsMul (A B : LocalLinkObsG (ZMod 2)) : LocalLinkObsG (ZMod 2) where
  fn := fun ω => A.fn ω * B.fn ω
  supp := A.supp ∪ B.supp
  bound := A.bound * B.bound
  bound_nonneg := mul_nonneg A.bound_nonneg B.bound_nonneg
  abs_le_bound := fun ω => by
    rw [abs_mul]
    exact mul_le_mul (A.abs_le_bound ω) (B.abs_le_bound ω) (abs_nonneg _) A.bound_nonneg
  cont := A.cont.mul B.cont
  dep := fun ω₁ ω₂ h => by
    rw [A.dep ω₁ ω₂ (fun e he => h e (Finset.mem_union_left _ he)),
        B.dep ω₁ ω₂ (fun e he => h e (Finset.mem_union_right _ he))]

/-- Infinite-volume expectation of a local observable on the small-`β` strip `StripSmallBeta`. -/
def ghInfExpectSmallBeta (β κ : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  localInfExpect (μZ2Higgs κ) (z2PlaqPhi β) 0 F

lemma expectGH4D_full_localGaugeInvObsOfProca_eq_localBoxExpectFree
    (lo : SiteZ4) (L : Fin 4 → ℕ) (β κ : ℝ) (F : LocalLinkObsG (ZMod 2)) :
    expectGH4D_full L β κ (localGaugeInvObsOfProca lo L F) =
      localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L F := by
  rw [expectGH4D_localGaugeInvObs_eq_proca, localBoxExpectFree_z2Higgs_eq_expectProca4D]

/-- **Small-`β` Infinite-Volume Limit, Arbitrary Fixed-BC & Torus Independence, and DLR Uniqueness:**
Across ALL `(β, κ) ∈ StripSmallBeta` (arbitrary `κ ≥ 0`), free-BC gauge-invariant expectations,
arbitrary fixed-BC expectations (free, cold, and all fixed `U_bdry`), and periodic 4-torus
expectations all converge to `ghInfExpectSmallBeta β κ F`, and every infinite-volume DLR Gibbs
state agrees with `ghInfExpectSmallBeta β κ`. -/
theorem tendsto_ghExpectSmallBeta_free_bc_torus_and_dlr {β κ : ℝ} (hMem : (β, κ) ∈ StripSmallBeta)
    (F : LocalLinkObsG (ZMod 2)) :
    (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      Tendsto (fun k => expectGH4D_full (L k) β κ (localGaugeInvObsOfProca (lo k) (L k) F))
        atTop (𝓝 (ghInfExpectSmallBeta β κ F))) ∧
    (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
      ∀ (U_bdry : ∀ k, Z2Config4D (L k)) (ω_ext : ℕ → LinkZ4 → ZMod 2),
      Tendsto (fun k => expectProcaBC4D (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β κ F)
        atTop (𝓝 (ghInfExpectSmallBeta β κ F))) ∧
    (∀ (L : ℕ → ℕ) [∀ k, NeZero (L k)], Tendsto L atTop atTop →
      Tendsto (fun k => localTorusExpect (μZ2Higgs κ) (z2PlaqPhi β) (L k) F)
        atTop (𝓝 (ghInfExpectSmallBeta β κ F))) ∧
    (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      ∀ (ν : Measure (LinkZ4 → ZMod 2)) [IsProbabilityMeasure ν],
      (∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, localGibbsKernel (μZ2Higgs κ) (z2PlaqPhi β) (lo k) (L k) F ω ∂ν) →
      ∫ ω, F.fn ω ∂ν = ghInfExpectSmallBeta β κ F) := by
  have hβ0 : 0 ≤ β := hMem.1
  have hSmall := smallBeta_dlr_bound hMem
  have hφCont : Continuous (z2PlaqPhi β) := continuous_of_discreteTopology
  refine ⟨fun hExh => ?_, fun hExh E_bdry hEsub U_bdry ω_ext => ?_, fun L _ hL => ?_, fun hExh ν _ hDLR => ?_⟩
  · simp_rw [expectGH4D_full_localGaugeInvObsOfProca_eq_localBoxExpectFree]
    exact tendsto_localBoxExpectFree_arbitrary_exhaustion (μZ2Higgs κ) (z2PlaqPhi β) 0
      hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hExh F
  · simp_rw [← localBoxExpectBC_z2Higgs_eq_expectProcaBC4D]
    exact tendsto_localBoxExpectBC_arbitrary_exhaustion (μZ2Higgs κ) (z2PlaqPhi β) 0
      hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hExh E_bdry hEsub U_bdry ω_ext F
  · exact tendsto_localTorusExpect (μZ2Higgs κ) (z2PlaqPhi β) 0
      hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hL F
  · exact dlr_unique_gibbs_state_of_localPlaq (μZ2Higgs κ) (z2PlaqPhi β) 0
      hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hExh ν F hDLR

private lemma smallBeta_box_connCorr_le {β κ : ℝ} (hMem : (β, κ) ∈ StripSmallBeta)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (A B : LocalLinkObsG (ZMod 2))
    (hMA : BoxLinkMargin lo L A.supp 1) (hMB : BoxLinkMargin lo L B.supp 1) :
    |localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L (localLinkObsMul A B) -
     localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L A *
     localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L B| ≤
      A.bound * B.bound * multiPlaqGapPrefactor A.supp.card B.supp.card *
        Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ)) := by
  have hβ0 : 0 ≤ β := hMem.1
  have hSmall := smallBeta_dlr_bound hMem
  have hφCont : Continuous (z2PlaqPhi β) := continuous_of_discreteTopology
  by_cases hAb0 : A.bound = 0
  · have hA0 : ∀ ω, A.fn ω = 0 := fun ω => abs_nonpos_iff.mp (hAb0 ▸ A.abs_le_bound ω)
    have hE1 : localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L A = 0 := by
      unfold localBoxExpectFree glExpect; simp_rw [hA0, zero_mul, integral_zero, zero_div]
    have hE12 : localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L (localLinkObsMul A B) = 0 := by
      unfold localBoxExpectFree glExpect localLinkObsMul; dsimp only
      simp_rw [hA0, zero_mul, integral_zero, zero_div]
    rw [hE1, hE12, zero_mul, sub_self, abs_zero, hAb0, zero_mul, zero_mul, zero_mul]
  · by_cases hBb0 : B.bound = 0
    · have hB0 : ∀ ω, B.fn ω = 0 := fun ω => abs_nonpos_iff.mp (hBb0 ▸ B.abs_le_bound ω)
      have hE2 : localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L B = 0 := by
        unfold localBoxExpectFree glExpect; simp_rw [hB0, zero_mul, integral_zero, zero_div]
      have hE12 : localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L (localLinkObsMul A B) = 0 := by
        unfold localBoxExpectFree glExpect localLinkObsMul; dsimp only
        simp_rw [hB0, mul_zero, zero_mul, integral_zero, zero_div]
      rw [hE2, hE12, mul_zero, sub_self, abs_zero, hBb0, mul_zero, zero_mul, zero_mul]
    · have hApos : 0 < A.bound := lt_of_le_of_ne A.bound_nonneg (Ne.symm hAb0)
      have hBpos : 0 < B.bound := lt_of_le_of_ne B.bound_nonneg (Ne.symm hBb0)
      obtain ⟨hIntA, _, hCardA, _⟩ := coverPlaqs4D_margin_of_boxLinkMargin hMA
      obtain ⟨hIntB, _, hCardB, _⟩ := coverPlaqs4D_margin_of_boxLinkMargin hMB
      let BA : Finset (Link4D L) := Finset.univ.filter fun e => shiftedEmbedLink4D lo e ∈ A.supp
      let BB : Finset (Link4D L) := Finset.univ.filter fun e => shiftedEmbedLink4D lo e ∈ B.supp
      let PA : Finset (Plaq4D' L) := coverPlaqs4D BA hIntA
      let PB : Finset (Plaq4D' L) := coverPlaqs4D BB hIntB
      have hImgA : BA.image (shiftedEmbedLink4D lo) = A.supp := by
        ext x; simp only [BA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun hx => by obtain ⟨e, rfl⟩ := liftLinkOfMargin hMA hx; exact ⟨e, hx, rfl⟩⟩
      have hImgB : BB.image (shiftedEmbedLink4D lo) = B.supp := by
        ext x; simp only [BB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun hx => by obtain ⟨e, rfl⟩ := liftLinkOfMargin hMB hx; exact ⟨e, hx, rfl⟩⟩
      let f₁ : LinkCfg (ZMod 2) L → ℝ := fun U => A.fn (extendBoxG lo U (fun _ => 0)) / A.bound
      let f₂ : LinkCfg (ZMod 2) L → ℝ := fun U => B.fn (extendBoxG lo U (fun _ => 0)) / B.bound
      have hScale : localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L (localLinkObsMul A B) -
          localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L A *
          localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L B =
          (A.bound * B.bound) * ppConnCorr (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₁ f₂ := by
        have hE1 : ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₁ =
            localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L A / A.bound := by
          change ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₁ =
            ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) (fun U => A.fn (extendBoxG lo U (fun _ => 0))) / A.bound
          unfold ppExpect f₁; simp_rw [div_mul_eq_mul_div, integral_div]; rw [div_right_comm]
        have hE2 : ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₂ =
            localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L B / B.bound := by
          change ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₂ =
            ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) (fun U => B.fn (extendBoxG lo U (fun _ => 0))) / B.bound
          unfold ppExpect f₂; simp_rw [div_mul_eq_mul_div, integral_div]; rw [div_right_comm]
        have hE12 : ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) (fun U => f₁ U * f₂ U) =
            localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L (localLinkObsMul A B) / (A.bound * B.bound) := by
          change ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) (fun U => f₁ U * f₂ U) =
            ppExpect (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β))
              (fun U => A.fn (extendBoxG lo U (fun _ => 0)) * B.fn (extendBoxG lo U (fun _ => 0))) / (A.bound * B.bound)
          unfold ppExpect f₁ f₂
          have hEq : ∀ U : LinkCfg (ZMod 2) L,
              A.fn (extendBoxG lo U (fun _ => 0)) / A.bound * (B.fn (extendBoxG lo U (fun _ => 0)) / B.bound) *
                ppWeight (boxPlaqPerturbOf (z2PlaqPhi β)) U =
              (A.fn (extendBoxG lo U (fun _ => 0)) * B.fn (extendBoxG lo U (fun _ => 0)) *
                ppWeight (boxPlaqPerturbOf (z2PlaqPhi β)) U) / (A.bound * B.bound) := fun U => by ring
          simp_rw [hEq, integral_div]; rw [div_right_comm]
        unfold ppConnCorr; rw [hE1, hE2, hE12]; field_simp [hApos.ne', hBpos.ne']
      rw [hScale, abs_mul, abs_of_pos (mul_pos hApos hBpos)]
      have hf₁Dep : ∀ U V : LinkCfg (ZMod 2) L, (∀ e ∈ SU2D4Coupled.plaqSetEdges PA, U e = V e) → f₁ U = f₁ V :=
        fun U V hUV => congrArg (· / A.bound) (A.dep _ _ fun x hx => by
          obtain ⟨e, rfl⟩ := liftLinkOfMargin hMA hx
          rw [extendBoxG_apply_emb, extendBoxG_apply_emb]
          exact hUV e (subset_plaqSetEdges_coverPlaqs4D BA hIntA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)))
      have hf₂Dep : ∀ U V : LinkCfg (ZMod 2) L, (∀ e ∈ SU2D4Coupled.plaqSetEdges PB, U e = V e) → f₂ U = f₂ V :=
        fun U V hUV => congrArg (· / B.bound) (B.dep _ _ fun x hx => by
          obtain ⟨e, rfl⟩ := liftLinkOfMargin hMB hx
          rw [extendBoxG_apply_emb, extendBoxG_apply_emb]
          exact hUV e (subset_plaqSetEdges_coverPlaqs4D BB hIntB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)))
      have hDecay := ppConnCorr_uniform_exp_decay (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β))
        (continuous_boxPlaqPerturbOf hφCont) (boxPlaqPerturbOf_dep (z2PlaqPhi β))
        (tanh_nonneg hβ0) (fun _ _ => abs_z2PlaqPhi_le hβ0 _) hSmall PA PB f₁ f₂
        ((A.cont.comp (continuous_extendBoxG lo _)).div_const A.bound)
        ((B.cont.comp (continuous_extendBoxG lo _)).div_const B.bound)
        (fun U => by unfold f₁; rw [abs_div, abs_of_pos hApos, div_le_one hApos]; exact A.abs_le_bound _)
        (fun U => by unfold f₂; rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]; exact B.abs_le_bound _)
        hf₁Dep hf₂Dep
      have hDist : plaqSetDist4D PA PB = linkSetDistZ4 A.supp B.supp := by
        rw [plaqSetDist4D_coverPlaqs4D_eq_linkSetDistZ4 lo BA BB hIntA hIntB, hImgA, hImgB]
      rw [hDist] at hDecay
      calc (A.bound * B.bound) * |ppConnCorr (μZ2Higgs κ) (boxPlaqPerturbOf (z2PlaqPhi β)) f₁ f₂|
          ≤ (A.bound * B.bound) * (multiPlaqGapPrefactor PA.card PB.card *
              Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ))) :=
            mul_le_mul_of_nonneg_left hDecay (mul_nonneg hApos.le hBpos.le)
        _ ≤ (A.bound * B.bound) * (multiPlaqGapPrefactor A.supp.card B.supp.card *
              Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (multiPlaqGapPrefactor_mono ((card_coverPlaqs4D_le BA hIntA).trans_eq hCardA)
                ((card_coverPlaqs4D_le BB hIntB).trans_eq hCardB)) (Real.exp_nonneg _))
              (mul_nonneg hApos.le hBpos.le)
        _ = _ := by ring

/-- **Uniform Exponential Clustering on `StripSmallBeta` (Decay Rate at Least `1`):**
For EVERY `(β, κ) ∈ StripSmallBeta` (all `κ ≥ 0`) and EVERY pair of bounded continuous local
observables `A, B : LocalLinkObsG (ZMod 2)` (equivalently their gauge-invariant lifts
`localGaugeInvObsOfProca`), the infinite-volume truncated correlation decays exponentially in
`linkSetDistZ4 A.supp B.supp` at uniform rate `m = 1`. -/
theorem ghConnCorrSmallBeta_exp_decay {β κ : ℝ} (hMem : (β, κ) ∈ StripSmallBeta)
    (A B : LocalLinkObsG (ZMod 2)) :
    |ghInfExpectSmallBeta β κ (localLinkObsMul A B) -
      ghInfExpectSmallBeta β κ A * ghInfExpectSmallBeta β κ B| ≤
      A.bound * B.bound * multiPlaqGapPrefactor A.supp.card B.supp.card *
        Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ)) := by
  have hβ0 : 0 ≤ β := hMem.1
  have hSmall := smallBeta_dlr_bound hMem
  have hφCont : Continuous (z2PlaqPhi β) := continuous_of_discreteTopology
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun _ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp [centeredBox]; omega⟩,
     fun _ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp [centeredBox]; omega⟩⟩
  have hLimA := tendsto_localBoxExpectFree_arbitrary_exhaustion (μZ2Higgs κ) (z2PlaqPhi β) 0
    hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hCentExh A
  have hLimB := tendsto_localBoxExpectFree_arbitrary_exhaustion (μZ2Higgs κ) (z2PlaqPhi β) 0
    hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hCentExh B
  have hLimAB := tendsto_localBoxExpectFree_arbitrary_exhaustion (μZ2Higgs κ) (z2PlaqPhi β) 0
    hφCont (tanh_nonneg hβ0) (abs_z2PlaqPhi_le hβ0) hSmall hCentExh (localLinkObsMul A B)
  have hLimCorr : Tendsto (fun n =>
      |localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 (centeredBox n).lo (centeredBox n).L (localLinkObsMul A B) -
       localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 (centeredBox n).lo (centeredBox n).L A *
       localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 (centeredBox n).lo (centeredBox n).L B|)
      atTop (𝓝 |ghInfExpectSmallBeta β κ (localLinkObsMul A B) -
        ghInfExpectSmallBeta β κ A * ghInfExpectSmallBeta β κ B|) :=
    (hLimAB.sub (hLimA.mul hLimB)).abs
  refine le_of_tendsto hLimCorr ?_
  filter_upwards [eventually_boxLinkMargin hCentExh A.supp 1,
    eventually_boxLinkMargin hCentExh B.supp 1] with n hMA hMB
  exact smallBeta_box_connCorr_le hMem (centeredBox n).lo (centeredBox n).L A B hMA hMB

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
