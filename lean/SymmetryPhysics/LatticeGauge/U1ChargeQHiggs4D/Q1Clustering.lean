/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1ZeroBetaAndPath
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1ClusteringHelpers

/-!
# Charge-1 Volume-Uniform Exponential Clustering Across `OpenRegionU1FS`

Proves volume-uniform multi-plaquette exponential clustering (mass gap rate `m = 1`) for the 4D
compact `U(1)` charge-1 Villain–Higgs lattice model throughout the entire connected open domain
`OpenRegionU1FS = {p : ℝ × ℝ | (↑p.1, ↑p.2) ∈ OmegaU1FS}`:

1. **Integrated Plaquette-Product Rate (`exists_integrated_eta_rate_u1Q1`):**
   For every `(β, κ) ∈ OpenRegionU1FS`, there exists `ε ≥ 0` obeying `84 · 2²⁰ · e³ · ε ≤ 1` such
   that for EVERY finite 4D box `L` and EVERY plaquette set `S : Finset (Plaq4D' L)`,
   `∫ U, (∏ p ∈ S, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ ε ^ S.card`.
2. **Volume-Uniform Exponential Clustering (`u1Q1_uniform_exp_clustering`):**
   For every `(β, κ) ∈ OpenRegionU1FS`, every finite box `L`, every pair of finite plaquette sets
   `P₁, P₂ : Finset (Plaq4D' L)`, and every pair of continuous bounded observables `f₁, f₂`
   (`|f_i U| ≤ 1`) depending only on `plaqSetEdges P_i`,
   `|ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₁ f₂| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ))`,
   uniformly in the box size `L`.
3. **Unitary-Gauge Box Formulation (`u1Q1_uniform_exp_clustering_box`):**
   Transfers `u1Q1_uniform_exp_clustering` directly to unitary-gauge expectations on
   `BoxConfig4D (Lplus1 L)`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (PlaqZ4 LinkZ4 embedPlaq4D sum_biUnion_le_of_nonneg)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.U1D4Strong (U1 u1Cos continuous_u1Cos u1HaarMeasure)
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm
  bdryClusters4D forbiddenPolymers4D frontierClusters4D card_plaq4DEdges plaqSetEdges
  plaqSharesEdge4D_refl plaqSharesEdge4D_symm mem_PolymerBox4D mem_bdryClusters4D_iff
  mem_forbiddenPolymers4D_iff mem_frontierClusters4D_iff card_frontierClusters4D_le geom_sum_range_le')

noncomputable section

/-! ### 1. Integrated Plaquette-Product Decay Rate Across `OpenRegionU1FS` -/

private lemma abs_etaVillainR_eq_norm_etaVillainC {β : ℝ} (hβ : 0 < β) (u : U1) :
    |etaVillainR β u| = ‖etaVillainC (β : ℂ) u‖ := by
  unfold etaVillainC etaVillainR
  rw [hatVillainC_ofReal hβ u, hatVillainC_ofReal hβ 0, ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma continuous_etaVillainR (β : ℝ) : Continuous (etaVillainR β) :=
  ((continuous_hatVillainR β).div_const _).sub continuous_const

/-- **Integrated Plaquette-Product Decay Rate Across `OpenRegionU1FS`:**
For every `(β, κ) ∈ OpenRegionU1FS`, there exists `ε ≥ 0` with `84 * (2^20 * e^3 * ε) ≤ 1` such
that for EVERY finite 4D box `L` and EVERY `S : Finset (Plaq4D' L)`,
`∫ U, (∏ p ∈ S, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ ε ^ S.card`. -/
theorem exists_integrated_eta_rate_u1Q1 {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionU1FS) :
    ∃ ε : ℝ, 0 ≤ ε ∧ 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1 ∧
      ∀ (L : Fin 4 → ℕ) (S : Finset (Plaq4D' L)),
        ∫ U : LinkCfg U1 L, (∏ p ∈ S, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ ε ^ S.card := by
  have hβPos : 0 < β := by simpa using (mem_omegaU1FS_hatVillain_re_gt_half hp).1
  have hExp3 : Real.exp 3 ≤ 64 := exp_three_le_64'
  rcases hp with hSB | hHW
  · set r : ℝ := Real.exp (-invRe (β : ℂ) / 2)
    refine ⟨10 * r, by positivity, ?_, fun L S => ?_⟩
    · have hSmall : (2 : ℝ) ^ 36 * (160 * r) < 1 := hSB.2.2.2
      have h1 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (10 * r)) ≤ 84 * ((2 : ℝ) ^ 20 * 64 * (10 * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp3 (by positivity)) (by positivity)) (by norm_num)
      linarith
    · have hPt : ∀ U : LinkCfg U1 L, ∏ p ∈ S, |etaPlaq4D L β p U| ≤ (10 * r) ^ S.card := fun U =>
        (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => by
          unfold etaPlaq4D; rw [abs_etaVillainR_eq_norm_etaVillainC hβPos]
          exact (norm_etaVillainC_smallBeta hSB.1 hSB.2.2.1.le _).2.2).trans_eq (Finset.prod_const _)
      have hCont : Continuous (fun U : LinkCfg U1 L => ∏ p ∈ S, |etaPlaq4D L β p U|) :=
        continuous_finsetProd _ fun p _ => continuous_abs.comp (continuous_etaPlaq4D L β p)
      calc _ ≤ ∫ _U : LinkCfg U1 L, (10 * r) ^ S.card ∂(μLinkCfg (μU1Higgs κ) L) :=
            integral_mono (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hPt
        _ = (10 * r) ^ S.card := by simp [MeasureTheory.integral_const]
  · set M : ℝ := 4 * villainTailBound (invRe (β : ℂ))
    have hMnn : 0 ≤ M := mul_nonneg (by norm_num) (villainTailBound_nonneg (invRe_pos hHW.1))
    have hκ1 : 1 < κ := by simpa using hHW.2.2.2.1
    set ε : ℝ := M * (2880 / κ)
    refine ⟨ε, mul_nonneg hMnn (by positivity), ?_, fun L S => ?_⟩
    · have hSmall : (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe (β : ℂ)) / κ) < 1 := by
        simpa using hHW.2.2.2.2
      have hεLe : ε ≤ 184320 * villainTailBound (invRe (β : ℂ)) / κ := by
        have hEq : ε = 11520 * villainTailBound (invRe (β : ℂ)) / κ := by dsimp only [ε, M]; ring
        rw [hEq]; exact div_le_div_of_nonneg_right (by linarith [villainTailBound_nonneg (invRe_pos hHW.1)]) (by linarith)
      have h1 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 84 * ((2 : ℝ) ^ 20 * 64 * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp3 (by positivity))
          (mul_nonneg hMnn (by positivity))) (by norm_num)
      have h2 : 84 * ((2 : ℝ) ^ 20 * 64 * ε) ≤ (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe (β : ℂ)) / κ) := by
        have hC : (84 : ℝ) * (2 : ℝ) ^ 20 * 64 ≤ (2 : ℝ) ^ 36 := by norm_num
        calc 84 * ((2 : ℝ) ^ 20 * 64 * ε) = (84 * (2 : ℝ) ^ 20 * 64) * ε := by ring
          _ ≤ (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe (β : ℂ)) / κ) :=
              mul_le_mul hC hεLe (mul_nonneg hMnn (by positivity)) (by positivity)
      linarith
    · have hEqZ4 := integral_prod_plaqAngle4D_eq_z4 κ S (fun u => |etaVillainR β u|)
        (continuous_abs.comp (continuous_etaVillainR β))
      change ∫ U : LinkCfg U1 L, (∏ p ∈ S, |etaVillainR β (plaqAngle4D U p)|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ _
      rw [hEqZ4]
      set S' : Finset PlaqZ4 := S.map embedPlaq4D
      set E : Finset LinkZ4 := plaqSetLinksZ4 S'
      have hCardS' : S'.card = S.card := Finset.card_map _
      have hPt : ∀ A : E → U1,
          (∏ q ∈ S', |etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)|) * (∏ e : E, Real.exp (κ * u1Cos (A e))) ≤
          M ^ S'.card * ((∏ q ∈ S', (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
            (∏ e : E, Real.exp (κ * u1Cos (A e)))) := fun A => by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        calc ∏ q ∈ S', |etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)|
            ≤ ∏ q ∈ S', (M * (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => by
                rw [abs_etaVillainR_eq_norm_etaVillainC hβPos]
                exact norm_etaVillainC_higgsWedge hHW.1 hHW.2.1 _
          _ = M ^ S'.card * ∏ q ∈ S', (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hContL : Continuous (fun A : E → U1 =>
          (∏ q ∈ S', |etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)|) * (∏ e : E, Real.exp (κ * u1Cos (A e)))) :=
        (continuous_finsetProd _ fun q _ => (continuous_abs.comp (continuous_etaVillainR β)).comp
          (continuous_plaqAngleZ4_ext q)).mul
          (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp
            (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))
      have hContR : Continuous (fun A : E → U1 =>
          M ^ S'.card * ((∏ q ∈ S', (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
            (∏ e : E, Real.exp (κ * u1Cos (A e))))) :=
        continuous_const.mul ((continuous_finsetProd _ fun q _ => continuous_const.sub
          (continuous_u1Cos.comp (continuous_plaqAngleZ4_ext q))).mul
          (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp
            (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e)))))
      have hIntLe := integral_mono (hContL.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
        (hContR.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _)) hPt
      rw [integral_const_mul] at hIntLe
      have hMom := higgs_plaqSet_moment_le hκ1.le S'
      calc ((z1HiggsR κ) ^ E.card)⁻¹ * ∫ A : E → U1,
            (∏ q ∈ S', |etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)|) * (∏ e : E, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 E)
          ≤ ((z1HiggsR κ) ^ E.card)⁻¹ * (M ^ S'.card * ∫ A : E → U1,
              (∏ q ∈ S', (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) * (∏ e : E, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 E)) :=
            mul_le_mul_of_nonneg_left hIntLe (inv_nonneg.mpr (pow_nonneg (z1HiggsR_pos κ).le _))
        _ = M ^ S'.card * (((z1HiggsR κ) ^ E.card)⁻¹ * ∫ A : E → U1,
              (∏ q ∈ S', (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) * (∏ e : E, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 E)) := by ring
        _ ≤ M ^ S'.card * (2880 / κ) ^ S'.card := mul_le_mul_of_nonneg_left hMom (pow_nonneg hMnn _)
        _ = ε ^ S.card := by rw [← mul_pow, hCardS']

/-! ### 2. Cluster Integral, Activity & Kotecký–Preiss Bounds from Integrated Rate -/

private lemma ppZ_pos_u1Q1 (L : Fin 4 → ℕ) (β κ : ℝ) :
    0 < ppZ (μU1Higgs κ) (etaPlaq4D L β) := by
  have hEq := u1Charge1UnitaryZ_eq_ppZ L β κ
  have hZpos : 0 < u1ChargeQUnitaryZ (Lplus1 L) 1 β κ := u1ChargeQUnitaryZ_pos (Lplus1 L) 1 β κ
  have hPrefPos : 0 < (z1HiggsR κ) ^ Fintype.card (Link4D L) * (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) :=
    mul_pos (pow_pos (z1HiggsR_pos κ) _) (pow_pos (hatVillainR_pos 0) _)
  rw [hEq] at hZpos
  exact pos_of_mul_pos_right hZpos hPrefPos.le

private lemma abs_ppClusterInt_le_u1Q1 {L : Fin 4 → ℕ} {β κ ε : ℝ}
    (hInt : ∀ S : Finset (Plaq4D' L),
      ∫ U : LinkCfg U1 L, (∏ p ∈ S, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ ε ^ S.card)
    {f : LinkCfg U1 L → ℝ} (hfCont : Continuous f) (hf1 : ∀ U, |f U| ≤ 1) (C : Finset (Plaq4D' L)) :
    |ppClusterInt (μU1Higgs κ) (etaPlaq4D L β) f C| ≤ ε ^ C.card := by
  unfold ppClusterInt
  have hContL : Continuous (fun U : LinkCfg U1 L => f U * ∏ p ∈ C, etaPlaq4D L β p U) :=
    hfCont.mul (continuous_finsetProd _ fun p _ => continuous_etaPlaq4D L β p)
  have hContR : Continuous (fun U : LinkCfg U1 L => ∏ p ∈ C, |etaPlaq4D L β p U|) :=
    continuous_finsetProd _ fun p _ => continuous_abs.comp (continuous_etaPlaq4D L β p)
  calc |∫ U : LinkCfg U1 L, (f U * ∏ p ∈ C, etaPlaq4D L β p U) ∂(μLinkCfg (μU1Higgs κ) L)|
      ≤ ∫ U : LinkCfg U1 L, |f U * ∏ p ∈ C, etaPlaq4D L β p U| ∂(μLinkCfg (μU1Higgs κ) L) :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ U : LinkCfg U1 L, (∏ p ∈ C, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) :=
        integral_mono (hContL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).abs
          (hContR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun U => by
            rw [abs_mul, Finset.abs_prod]
            exact (mul_le_mul_of_nonneg_right (hf1 U) (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans_eq (one_mul _)
    _ ≤ ε ^ C.card := hInt C

private lemma koteckyPreissDecayCond_u1Q1 {L : Fin 4 → ℕ} {β κ ε : ℝ} (hε0 : 0 ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    (hInt : ∀ S : Finset (Plaq4D' L),
      ∫ U : LinkCfg U1 L, (∏ p ∈ S, |etaPlaq4D L β p U|) ∂(μLinkCfg (μU1Higgs κ) L) ≤ ε ^ S.card) :
    KoteckyPreissDecayCond (@incompat4D L) (ppActivityC (μU1Higgs κ) (etaPlaq4D L β))
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * ε
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0; have hu1 : u < 1 := by linarith
  have hAct : ∀ γ : Finset (Plaq4D' L), |ppActivity (μU1Higgs κ) (etaPlaq4D L β) γ| ≤ ε ^ γ.card := fun γ => by
    have hEq : ppActivity (μU1Higgs κ) (etaPlaq4D L β) γ = ppClusterInt (μU1Higgs κ) (etaPlaq4D L β) (fun _ => 1) γ := by
      unfold ppActivity ppClusterInt; simp
    rw [hEq]; exact abs_ppClusterInt_le_u1Q1 hInt continuous_const (fun _ => by norm_num) γ
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
      ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Plaq4D' L)
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
        ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc _ ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, (ε * Real.exp 3) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, ppActivityC, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + 2 * (γ'.card : ℝ) = (γ'.card : ℝ) * 3 by ring]
              exact mul_le_mul_of_nonneg_right (hAct γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * (ε * Real.exp 3) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 3) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L))
              simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc) (pow_nonneg (mul_nonneg hε0 (Real.exp_nonneg 3)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc _ ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m),
              ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
            ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
        (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc _ ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
            ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖ppActivityC (μU1Higgs κ) (etaPlaq4D L β) γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc _ ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p)))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

/-! ### 3. Volume-Uniform Exponential Clustering Across `OpenRegionU1FS` -/

/-- **Charge-1 Volume-Uniform Exponential Clustering Across `OpenRegionU1FS`:**
For EVERY `(β, κ) ∈ OpenRegionU1FS`, EVERY finite 4D box `L`, EVERY pair of finite plaquette sets
`P₁, P₂ : Finset (Plaq4D' L)`, and EVERY pair of continuous observables `f₁, f₂ : LinkCfg U1 L → ℝ`
with `|f_i U| ≤ 1` depending only on `plaqSetEdges P_i`,
`|ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₁ f₂| ≤
    multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ))`. -/
theorem u1Q1_uniform_exp_clustering {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionU1FS)
    (L : Fin 4 → ℕ) (P₁ P₂ : Finset (Plaq4D' L)) (f₁ f₂ : LinkCfg U1 L → ℝ)
    (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁1 : ∀ U, |f₁ U| ≤ 1) (hf₂1 : ∀ U, |f₂ U| ≤ 1)
    (hf₁Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ plaqSetEdges P₂, U e = V e) → f₂ U = f₂ V) :
    |ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₁ f₂| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) := by
  obtain ⟨ε, hε0, hSmall, hIntAll⟩ := exists_integrated_eta_rate_u1Q1 hp
  have hInt := hIntAll L
  have hZpos : 0 < ppZ (μU1Higgs κ) (etaPlaq4D L β) := ppZ_pos_u1Q1 L β κ
  have hCont := continuous_etaPlaq4D L β
  have hDep := etaPlaq4D_dep L β
  have hConstLeft : ∀ g₁ g₂ : LinkCfg U1 L → ℝ, (∀ U V, g₁ U = g₁ V) →
      ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) g₁ g₂ = 0 := fun g₁ g₂ hg₁ => by
    let U₀ : LinkCfg U1 L := fun _ => (0 : U1)
    have h1 : ∀ U, g₁ U = g₁ U₀ := fun U => hg₁ U U₀
    have hE1 : ppExpect (μU1Higgs κ) (etaPlaq4D L β) g₁ = g₁ U₀ := by
      unfold ppExpect; simp_rw [h1]; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ hZpos.ne'
    have hE12 : ppExpect (μU1Higgs κ) (etaPlaq4D L β) (fun U => g₁ U * g₂ U) =
        g₁ U₀ * ppExpect (μU1Higgs κ) (etaPlaq4D L β) g₂ := by
      unfold ppExpect; simp_rw [h1, mul_assoc]; rw [integral_const_mul, mul_div_assoc]
    unfold ppConnCorr; rw [hE1, hE12, sub_self]
  by_cases hP₁ : P₁.Nonempty
  · by_cases hP₂ : P₂.Nonempty
    · have hDecay := koteckyPreissDecayCond_u1Q1 hε0 hSmall hInt
      set μ₀ := μU1Higgs κ; set η := etaPlaq4D L β
      set B₁ := plaqSetEdges P₁; set B₂ := plaqSetEdges P₂; set B₁₂ := B₁ ∪ B₂
      set d : ℝ := (plaqSetDist4D P₁ P₂ : ℝ); set E0 : ℝ := Real.exp (1 + 4 * ((P₁.card + P₂.card : ℕ) : ℝ))
      have hB₁R : (B₁.card : ℝ) ≤ 4 * (P₁.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le_u1 P₁
      have hB₂R : (B₂.card : ℝ) ≤ 4 * (P₂.card : ℝ) := by exact_mod_cast card_plaqSetEdges_le_u1 P₂
      have hB₁₂R : (B₁₂.card : ℝ) ≤ 4 * ((P₁.card + P₂.card : ℕ) : ℝ) := by
        have : (B₁₂.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast Finset.card_union_le B₁ B₂
        rw [Nat.cast_add]; linarith
      have hSumB : ∀ P : Finset (Plaq4D' L),
          ∑ C ∈ bdryClusters4D (plaqSetEdges P), ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ 2 * (2 : ℝ) ^ (24 * P.card) := fun P => by
        have hF : ((plaqSetEdges P).biUnion incidentPlaqs4D).card ≤ 24 * P.card := by
          have := card_biUnion_incidentPlaqs4D_le_u1 (plaqSetEdges P); have := card_plaqSetEdges_le_u1 P; omega
        exact (sum_bdryClusters_exp3_le_pp (plaqSetEdges P) hε0 (by linarith)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))
      have hSumU : ∑ C ∈ bdryClusters4D B₁₂, ε ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
          2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
        have hF : (B₁₂.biUnion incidentPlaqs4D).card ≤ 24 * (P₁.card + P₂.card) := by
          have := card_biUnion_incidentPlaqs4D_le_u1 B₁₂
          have : B₁₂.card ≤ 4 * P₁.card + 4 * P₂.card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add (card_plaqSetEdges_le_u1 P₁) (card_plaqSetEdges_le_u1 P₂))
          omega
        exact (sum_bdryClusters_exp3_le_pp B₁₂ hε0 (by linarith)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num))
      have hSumProd : ∑ x ∈ bdryClusters4D B₁ ×ˢ bdryClusters4D B₂,
          (ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) * (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ))) ≤
          4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
        refine (mul_le_mul (hSumB P₁) (hSumB P₂)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hε0 _) (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
        rw [show 24 * (P₁.card + P₂.card) = 24 * P₁.card + 24 * P₂.card by omega, pow_add]; ring
      have hf₁₂1 : ∀ U, |f₁ U * f₂ U| ≤ 1 := fun U => by
        rw [abs_mul]; exact (mul_le_mul (hf₁1 U) (hf₂1 U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hTerm1 : ‖∑ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
          (ppClusterInt μ₀ η (fun U => f₁ U * f₂ U) C : ℂ) * ppPolyRatio μ₀ η B₁₂ C‖ ≤
          2 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ C ∈ (bdryClusters4D B₁₂).filter
            (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
            ‖(ppClusterInt μ₀ η (fun U => f₁ U * f₂ U) C : ℂ) * ppPolyRatio μ₀ η B₁₂ C‖ ≤
              (E0 * Real.exp (-d)) * (ε ^ C.card * Real.exp (3 * (C.card : ℝ))) := fun C hC => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hI := abs_ppClusterInt_le_u1Q1 hInt (hf₁Cont.mul hf₂Cont) hf₁₂1 C
          have hR : ‖ppPolyRatio μ₀ η B₁₂ C‖ ≤ Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₁₂ C hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (C.card : ℝ) + 1 := by
            exact_mod_cast bridging_setDist_le_card_add_one_u1 (Finset.mem_filter.mp hC).2
          have hExp : Real.exp (4 * ((P₁.card + P₂.card : ℕ) : ℝ) + (C.card : ℝ)) ≤ (E0 * Real.exp (-d)) * Real.exp (3 * (C.card : ℝ)) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
          exact (mul_le_mul hI (hR.trans hExp) (norm_nonneg _) (pow_nonneg hε0 _)).trans_eq (by ring)
        refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans ?_
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hSumU (by positivity)).trans_eq (by ring)
      have hTerm2 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
            (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
          48 * (P₁.card : ℝ) * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
              (ppPolyRatio μ₀ η B₁₂ (x.1 ∪ x.2) - ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
              (12 * (P₁.card : ℝ) * E0 * Real.exp (-d)) *
                ((ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul (abs_ppClusterInt_le_u1Q1 hInt hf₁Cont hf₁1 x.1)
              (abs_ppClusterInt_le_u1Q1 hInt hf₂Cont hf₂1 x.2) (abs_nonneg _) (pow_nonneg hε0 _))
            (decoupled_pp_polyRatio_diff_le_u1 μ₀ η hP₁ hP₂ hDecay hC₁ hC₂) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hε0 _) (pow_nonneg hε0 _))).trans_eq (by ring)
        refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans ?_
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hSumProd (by positivity)).trans_eq (by ring)
      have hTerm3 : ‖∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
          (ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
            (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
          4 * (2 : ℝ) ^ (24 * (P₁.card + P₂.card)) * E0 * Real.exp (-d) := by
        have hEach : ∀ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
            ‖(ppClusterInt μ₀ η f₁ x.1 : ℂ) * (ppClusterInt μ₀ η f₂ x.2 : ℂ) *
              (ppPolyRatio μ₀ η B₁ x.1 * ppPolyRatio μ₀ η B₂ x.2)‖ ≤
              (E0 * Real.exp (-d)) *
                ((ε ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) *
                  (ε ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hP, hNot⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hR1 : ‖ppPolyRatio μ₀ η B₁ x.1‖ ≤ Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₁ x.1 hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hR2 : ‖ppPolyRatio μ₀ η B₂ x.2‖ ≤ Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) :=
            (forbidden_ratio_le_exp_pp μ₀ η B₂ x.2 hDecay).trans (Real.exp_le_exp.mpr (by linarith))
          have hD : (plaqSetDist4D P₁ P₂ : ℝ) ≤ (x.1.card : ℝ) + (x.2.card : ℝ) + 1 := by
            exact_mod_cast overlapping_setDist_le_cards_add_one_u1 hC₁ hC₂ hNot
          have hExp : Real.exp (4 * (P₁.card : ℝ) + (x.1.card : ℝ)) * Real.exp (4 * (P₂.card : ℝ) + (x.2.card : ℝ)) ≤
              (E0 * Real.exp (-d)) * (Real.exp (3 * (x.1.card : ℝ)) * Real.exp (3 * (x.2.card : ℝ))) := by
            simp only [E0, d]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) x.1.card, Nat.cast_nonneg (α := ℝ) x.2.card])
          exact (mul_le_mul (mul_le_mul (abs_ppClusterInt_le_u1Q1 hInt hf₁Cont hf₁1 x.1)
              (abs_ppClusterInt_le_u1Q1 hInt hf₂Cont hf₂1 x.2) (abs_nonneg _) (pow_nonneg hε0 _))
            ((mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans hExp)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (pow_nonneg hε0 _) (pow_nonneg hε0 _))).trans_eq (by ring)
        refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))).trans ?_
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hSumProd (by positivity)).trans_eq (by ring)
      have hTri : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)
      have hNorm : |ppConnCorr μ₀ η f₁ f₂| = ‖((ppConnCorr μ₀ η f₁ f₂ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hNorm, ppConnCorr_three_term_decomp μ₀ η hCont hDep B₁ B₂ f₁ f₂ hf₁Cont hf₂Cont hf₁Dep hf₂Dep]
      refine (hTri _ _ _).trans ((add_le_add (add_le_add hTerm1 hTerm2) hTerm3).trans_eq ?_)
      unfold multiPlaqGapPrefactor; simp only [E0, d]; ring
    · have hEmpty : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₂
      subst hEmpty
      have hSym : ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₁ f₂ = ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₂ f₁ := by
        unfold ppConnCorr; rw [mul_comm (ppExpect _ _ f₁)]; congr 1; unfold ppExpect; simp_rw [mul_comm (f₁ _)]
      rw [hSym, hConstLeft f₂ f₁ (fun U V => hf₂Dep U V (by simp [plaqSetEdges])), abs_zero]
      exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)
  · have hEmpty : P₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₁
    subst hEmpty
    rw [hConstLeft f₁ f₂ (fun U V => hf₁Dep U V (by simp [plaqSetEdges])), abs_zero]
    exact mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _)

/-- **Unitary-Gauge Box Formulation of Volume-Uniform Exponential Clustering:**
Directly transfers `u1Q1_uniform_exp_clustering` to connected expectations of the original
finite-box model `u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ` on `BoxConfig4D (Lplus1 L)`. -/
theorem u1Q1_uniform_exp_clustering_box {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionU1FS)
    (L : Fin 4 → ℕ) (P₁ P₂ : Finset (Plaq4D' L)) (F₁ F₂ : BoxConfig4D (Lplus1 L) → ℝ)
    (hF₁Cont : Continuous F₁) (hF₂Cont : Continuous F₂)
    (hF₁1 : ∀ A, |F₁ A| ≤ 1) (hF₂1 : ∀ A, |F₂ A| ≤ 1)
    (hF₁Dep : ∀ A B, (∀ e ∈ plaqSetEdges P₁, A ((boxCell1EquivLink4D L).symm e) = B ((boxCell1EquivLink4D L).symm e)) → F₁ A = F₁ B)
    (hF₂Dep : ∀ A B, (∀ e ∈ plaqSetEdges P₂, A ((boxCell1EquivLink4D L).symm e) = B ((boxCell1EquivLink4D L).symm e)) → F₂ A = F₂ B) :
    |(∫ A : BoxConfig4D (Lplus1 L), (F₁ A * F₂ A) * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
        u1ChargeQUnitaryZ (Lplus1 L) 1 β κ -
      ((∫ A : BoxConfig4D (Lplus1 L), F₁ A * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
        u1ChargeQUnitaryZ (Lplus1 L) 1 β κ) *
      ((∫ A : BoxConfig4D (Lplus1 L), F₂ A * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
        u1ChargeQUnitaryZ (Lplus1 L) 1 β κ)| ≤
      multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ)) := by
  let f₁ : LinkCfg U1 L → ℝ := fun U => F₁ (U ∘ boxCell1EquivLink4D L)
  let f₂ : LinkCfg U1 L → ℝ := fun U => F₂ (U ∘ boxCell1EquivLink4D L)
  have hBack : ∀ (F : BoxConfig4D (Lplus1 L) → ℝ) (A : BoxConfig4D (Lplus1 L)),
      F ((A ∘ (boxCell1EquivLink4D L).symm) ∘ boxCell1EquivLink4D L) = F A := fun F A => by
    congr 1; funext c; simp
  have hEq1 : (∫ A : BoxConfig4D (Lplus1 L), F₁ A * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
      u1ChargeQUnitaryZ (Lplus1 L) 1 β κ = ppExpect (μU1Higgs κ) (etaPlaq4D L β) f₁ := by
    have h := u1Charge1UnitaryExpect_eq_ppExpect L β κ f₁
    simpa only [f₁, hBack F₁] using h
  have hEq2 : (∫ A : BoxConfig4D (Lplus1 L), F₂ A * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
      u1ChargeQUnitaryZ (Lplus1 L) 1 β κ = ppExpect (μU1Higgs κ) (etaPlaq4D L β) f₂ := by
    have h := u1Charge1UnitaryExpect_eq_ppExpect L β κ f₂
    simpa only [f₂, hBack F₂] using h
  have hEq12 : (∫ A : BoxConfig4D (Lplus1 L), (F₁ A * F₂ A) * u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
      u1ChargeQUnitaryZ (Lplus1 L) 1 β κ = ppExpect (μU1Higgs κ) (etaPlaq4D L β) (fun U => f₁ U * f₂ U) := by
    have h := u1Charge1UnitaryExpect_eq_ppExpect L β κ (fun U => f₁ U * f₂ U)
    simpa only [f₁, f₂, hBack F₁, hBack F₂] using h
  rw [hEq1, hEq2, hEq12]
  exact u1Q1_uniform_exp_clustering hp L P₁ P₂ f₁ f₂
    (hF₁Cont.comp (continuous_pi fun c => continuous_apply (boxCell1EquivLink4D L c)))
    (hF₂Cont.comp (continuous_pi fun c => continuous_apply (boxCell1EquivLink4D L c)))
    (fun U => hF₁1 _) (fun U => hF₂1 _)
    (fun U V hUV => hF₁Dep _ _ fun e he => by simp [hUV e he])
    (fun U V hUV => hF₂Dep _ _ fun e he => by simp [hUV e he])

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
