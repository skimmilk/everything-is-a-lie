/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaBoxDefects

/-!
# Large-`κ` Gauge-Invariant Local Expectations, BC Independence, Overlap Agreement & Clustering

Across the entire deep-Higgs (large-`κ`) Fradkin–Shenker strip
`StripLargeKappa := {(β, κ) | 0 ≤ β ∧ 2^36 * exp (-2κ) < 1}` (uniformly for ALL `β ≥ 0`),
builds on `LargeKappaBoxDefects.lean` and the duplicate-lattice defect-link switching engine to prove:

1. **Thermodynamic Limit & Free/Cold BC Equality Uniformly in `β ≥ 0` (`tendsto_ghExpectLargeKappa_free_and_cold`):**
   For every bounded continuous local observable `F : LocalLinkObsG (ZMod 2)` (equivalently its
   gauge-invariant lift `localGaugeInvObsOfProca`), both free-BC gauge-invariant expectations
   `expectGH4D_full` and cold (`+1`) fixed-BC expectations `expectProcaBC4D ... (fun _ => 0)`
   converge along EVERY box exhaustion `IsBoxExhaustion lo L` to `ghInfExpectLargeKappa β κ F`.
2. **Arbitrary Fixed-BC Convergence in the Unfrustrated Sub-Region (`tendsto_ghExpectLargeKappa_arbitrary_bc_subregion`):**
   Whenever `0 ≤ β` and `2^36 * exp (-2κ + 12β) < 1`, expectations under ALL arbitrary fixed
   boundary configurations `U_bdry k` on `E_bdry k ⊆ boxBoundaryLinks (L k)` converge to
   `ghInfExpectLargeKappa β κ F`.
3. **Exact Overlap Agreement (`ghInfExpectLargeKappa_eq_smallBeta`):**
   On `StripSmallBeta ∩ StripLargeKappa`, `ghInfExpectLargeKappa β κ F = ghInfExpectSmallBeta β κ F`.
4. **Uniform-in-`β ≥ 0` Exponential Clustering (`ghConnCorrLargeKappa_exp_decay`,
   `ghConnCorrLargeKappa_uniform_gap_one`):**
   Truncated correlations of arbitrary local observables decay exponentially in `linkSetDistZ4`
   with rate `≥ 1` uniformly across ALL `(β, κ) ∈ StripLargeKappa`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2

noncomputable section

local instance instTopZMod2LKObs : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2LKObs : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2LKObs : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- Infinite-volume expectation of a local observable on the deep-Higgs strip `StripLargeKappa`. -/
def ghInfExpectLargeKappa (β κ : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  limUnder atTop (fun n => expectProca4D (centeredBox n).L β κ (fun U => F.fn (extendBoxG (centeredBox n).lo U (fun _ => 0))))

private lemma largeKappa_q_bound {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa) :
    (2 : ℝ) ^ 20 * Real.exp (-2 * κ) ≤ 1 / 2 := by
  have hK := hMem.2
  have hPos : 0 < Real.exp (-2 * κ) := Real.exp_pos _
  nlinarith [show (2 : ℝ) ^ 36 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 20 by norm_num]

private lemma largeKappa_free_diff_le {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa)
    {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (F : LocalLinkObsG (ZMod 2)) {d : ℕ}
    (hM₁ : BoxLinkMargin lo₁ L₁ F.supp (d + 2)) (hM₂ : BoxLinkMargin lo₂ L₂ F.supp (d + 2)) :
    |expectProca4D L₁ β κ (fun U => F.fn (extendBoxG lo₁ U (fun _ => 0))) -
     expectProca4D L₂ β κ (fun U => F.fn (extendBoxG lo₂ U (fun _ => 0)))| ≤
      152 * F.bound * (F.supp.card : ℝ) * ((2 : ℝ) ^ 20 * Real.exp (-2 * κ)) ^ d := by
  rw [expectProca4D_eq_ambient_defect lo₁ L₁ β κ F, expectProca4D_eq_ambient_defect lo₂ L₂ β κ F]
  have ⟨hP1, _, hM1p⟩ := boxInteriorLinks_props lo₁ L₁
  have ⟨hP2, _, hM2p⟩ := boxInteriorLinks_props lo₂ L₂
  set G := boxInteriorLinks lo₁ L₁ ∩ boxInteriorLinks lo₂ L₂
  refine abs_defectExpect_diff_le (S := F.supp) (G := G) (W_int := ambientDefectWeight β κ)
    (Finset.subset_inter (hM1p hM₁).1 (hM2p hM₂).1)
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    (Finset.inter_subset_right.trans (Finset.filter_subset _ _))
    (fun e _ heNotG s hs => by
      rw [Finset.mem_inter, not_and_or] at heNotG
      exact heNotG.elim (fun h1 => (hM1p hM₁).2 e h1 s hs) (fun h2 => (hM2p hM₂).2 e h2 s hs))
    F.bound_nonneg (Real.exp_nonneg _) (largeKappa_q_bound hMem)
    (fun D _ => boxDefectWeight_pos _ _ _ D) (fun D _ => boxDefectWeight_pos _ _ _ D)
    (fun A hA R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep,
        boxDefectWeight_eq_ambient_of_interior _ _ _ fun e he => hP1 e (Finset.mem_inter.mp (hA he)).1])
    (fun A hA R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep,
        boxDefectWeight_eq_ambient_of_interior _ _ _ fun e he => hP2 e (Finset.mem_inter.mp (hA he)).2])
    (fun A _ R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep]
      exact mul_le_mul_of_nonneg_right (boxDefectWeight_le_exp_neg_two_kappa _ hMem.1 κ A) (boxDefectWeight_pos _ _ _ R).le)
    (fun A _ R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep]
      exact mul_le_mul_of_nonneg_right (boxDefectWeight_le_exp_neg_two_kappa _ hMem.1 κ A) (boxDefectWeight_pos _ _ _ R).le)
    (fun D => F.abs_le_bound _) (fun _ _ h => evalObsOnDefects_dep F h)

private lemma largeKappa_bc_diff_free_le {β κ q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q)
    (hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2)
    (hqFree : Real.exp (-2 * κ) ≤ q)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (F : LocalLinkObsG (ZMod 2)) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp (d + 2))
    (hSplitBC : let E_amb := E_bdry.map (shiftedEmbedLink4D lo)
      let Λ_int := shiftedBoxLinks lo L \ E_amb
      let D_bdry := (E_bdry.filter fun e => U_bdry e = 1).map (shiftedEmbedLink4D lo)
      ∀ A ⊆ Λ_int, ∀ R ⊆ Λ_int, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) →
        boxDefectWeight (shiftedBoxPlaqs lo L) β κ ((A ∪ R) ∪ D_bdry) ≤
          q ^ A.card * boxDefectWeight (shiftedBoxPlaqs lo L) β κ (R ∪ D_bdry)) :
    |expectProcaBC4D lo L E_bdry U_bdry ω_ext β κ F -
     expectProca4D L β κ (fun U => F.fn (extendBoxG lo U (fun _ => 0)))| ≤
      152 * F.bound * (F.supp.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d := by
  have hM1 : BoxLinkMargin lo L F.supp 1 := fun e he ρ => by have := hM e he ρ; omega
  rw [expectProcaBC4D_eq_ambient_defect lo L hEsub U_bdry ω_ext β κ F hM1,
      expectProca4D_eq_ambient_defect lo L β κ F]
  have ⟨hP, hSepB, hMp⟩ := boxInteriorLinks_props lo L
  set E_amb := E_bdry.map (shiftedEmbedLink4D lo)
  set Λ_int := shiftedBoxLinks lo L \ E_amb
  set D_bdry := (E_bdry.filter fun e => U_bdry e = 1).map (shiftedEmbedLink4D lo)
  have hGsubInt : boxInteriorLinks lo L ⊆ Λ_int := fun e he =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, fun hE => by
      rcases Finset.mem_map.mp hE with ⟨e₀, he₀, rfl⟩
      exact hSepB _ he _ (Finset.mem_map.mpr ⟨e₀, hEsub he₀, rfl⟩) (linkAdjZ4_refl _)⟩
  refine abs_defectExpect_diff_le (S := F.supp) (G := boxInteriorLinks lo L) (W_int := ambientDefectWeight β κ)
    (hMp hM).1 hGsubInt (Finset.filter_subset _ _) (fun e _ heNot s hs => (hMp hM).2 e heNot s hs)
    F.bound_nonneg hq0 hqSmall
    (fun D _ => boxDefectWeight_pos _ _ _ _) (fun D _ => boxDefectWeight_pos _ _ _ _)
    (fun A hA R _ hSep => by
      rw [Finset.union_assoc, boxDefectWeight_union_separated _ _ _ fun a ha r hr => by
        rcases Finset.mem_union.mp hr with hrR | hrB
        · exact hSep a ha r hrR
        · rcases Finset.mem_map.mp hrB with ⟨e₀, he₀, rfl⟩
          exact hSepB a (hA ha) _ (Finset.mem_map.mpr ⟨e₀, hEsub (Finset.mem_filter.mp he₀).1, rfl⟩),
        boxDefectWeight_eq_ambient_of_interior _ _ _ fun e he => hP e (hA he)])
    (fun A hA R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep,
        boxDefectWeight_eq_ambient_of_interior _ _ _ fun e he => hP e (hA he)])
    hSplitBC
    (fun A _ R _ hSep => by
      rw [boxDefectWeight_union_separated _ _ _ hSep]
      exact mul_le_mul_of_nonneg_right ((boxDefectWeight_le_exp_neg_two_kappa _ hβ κ A).trans
        (pow_le_pow_left₀ (Real.exp_nonneg _) hqFree _)) (boxDefectWeight_pos _ _ _ R).le)
    (fun D => F.abs_le_bound _) (fun _ _ h => evalObsOnDefects_dep F h)

/-- **Large-`κ` Infinite-Volume Limit & Free/Cold BC Equality (Uniformly for ALL `β ≥ 0`):**
On ALL of `StripLargeKappa`, free-BC gauge-invariant expectations `expectGH4D_full` and cold (`+1`)
fixed-BC expectations converge along EVERY box exhaustion to `ghInfExpectLargeKappa β κ F`. -/
theorem tendsto_ghExpectLargeKappa_free_and_cold {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa)
    (F : LocalLinkObsG (ZMod 2)) :
    (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      Tendsto (fun k => expectGH4D_full (L k) β κ (localGaugeInvObsOfProca (lo k) (L k) F))
        atTop (𝓝 (ghInfExpectLargeKappa β κ F))) ∧
    (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
      ∀ (ω_ext : ℕ → LinkZ4 → ZMod 2),
      Tendsto (fun k => expectProcaBC4D (lo k) (L k) (E_bdry k) (fun _ => 0) (ω_ext k) β κ F)
        atTop (𝓝 (ghInfExpectLargeKappa β κ F))) := by
  set r : ℝ := (2 : ℝ) ^ 20 * Real.exp (-2 * κ)
  have hr0 : 0 ≤ r := by positivity
  have hrHalf : r ≤ 1 / 2 := largeKappa_q_bound hMem
  have hPow0 : Tendsto (fun d : ℕ => 152 * F.bound * (F.supp.card : ℝ) * r ^ d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith)).const_mul _
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun _ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp [centeredBox]; omega⟩,
     fun _ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp [centeredBox]; omega⟩⟩
  have hCentCauchy : CauchySeq (fun n => expectProca4D (centeredBox n).L β κ
      (fun U => F.fn (extendBoxG (centeredBox n).lo U (fun _ => 0)))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hPow0.eventually (gt_mem_nhds hε))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hCentExh F.supp (d + 2))
    refine ⟨N, fun m hm n hn => ?_⟩; rw [Real.dist_eq]
    exact (largeKappa_free_diff_le hMem F (hN m hm) (hN n hn)).trans_lt (hd d le_rfl)
  obtain ⟨Linf, hCentLim⟩ := cauchySeq_tendsto_of_complete hCentCauchy
  have hEqInf : ghInfExpectLargeKappa β κ F = Linf := hCentLim.limUnder_eq
  rw [hEqInf]
  have hFreeAll : ∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      Tendsto (fun k => expectProca4D (L k) β κ (fun U => F.fn (extendBoxG (lo k) U (fun _ => 0))))
        atTop (𝓝 Linf) := fun {lo L} hExh => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hPow0.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp (d + 2))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hCentExh F.supp (d + 2))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hCentLim) (ε / 2) (half_pos hε)
    let m := max N₁ N₂
    refine ⟨K₁, fun k hk => ?_⟩; rw [Real.dist_eq]
    have h1 := (largeKappa_free_diff_le hMem F (hK₁ k hk) (hN₁ m (le_max_left _ _))).trans_lt (hd d le_rfl)
    have h2 := hN₂ m (le_max_right _ _); rw [Real.dist_eq] at h2
    exact (abs_sub_le _ _ _).trans_lt (by linarith)
  refine ⟨fun hExh => ?_, fun {lo L} hExh E_bdry hEsub ω_ext => ?_⟩
  · simp_rw [expectGH4D_localGaugeInvObs_eq_proca]; exact hFreeAll hExh
  · have hFree := hFreeAll hExh
    rw [Metric.tendsto_atTop] at hFree ⊢; intro ε hε
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hPow0.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp (d + 2))
    obtain ⟨K₂, hK₂⟩ := hFree (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩; rw [Real.dist_eq]
    have h1 : |expectProcaBC4D (lo k) (L k) (E_bdry k) (fun _ => 0) (ω_ext k) β κ F -
        expectProca4D (L k) β κ (fun U => F.fn (extendBoxG (lo k) U (fun _ => 0)))| < ε / 2 := by
      have hZeroD : ((E_bdry k).filter fun _ => (0 : ZMod 2) = 1).map (shiftedEmbedLink4D (lo k)) = ∅ := by
        ext x; simp
      have hB := largeKappa_bc_diff_free_le hMem.1 (Real.exp_nonneg _) hrHalf le_rfl (hEsub k) (fun _ => 0)
        (ω_ext k) F (hK₁ k (le_trans (le_max_left _ _) hk)) (fun A _ R _ hSep => by
          dsimp only; rw [hZeroD, Finset.union_empty, Finset.union_empty, boxDefectWeight_union_separated _ _ _ hSep]
          exact mul_le_mul_of_nonneg_right (boxDefectWeight_le_exp_neg_two_kappa _ hMem.1 κ A) (boxDefectWeight_pos _ _ _ R).le)
      exact hB.trans_lt (hd d le_rfl)
    have h2 := hK₂ k (le_trans (le_max_right _ _) hk); rw [Real.dist_eq] at h2
    exact (abs_sub_le _ _ _).trans_lt (by linarith)

/-- **Arbitrary Fixed-BC Convergence in the Unfrustrated Large-`κ` Sub-Region:**
Whenever `0 ≤ β` and `2^36 * exp (-2κ + 12β) < 1`, expectations under EVERY arbitrary fixed
boundary configuration `U_bdry k` converge to `ghInfExpectLargeKappa β κ F`. -/
theorem tendsto_ghExpectLargeKappa_arbitrary_bc_subregion {β κ : ℝ} (hβ : 0 ≤ β)
    (hSub : (2 : ℝ) ^ 36 * Real.exp (-2 * κ + 12 * β) < 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Z2Config4D (L k)) (ω_ext : ℕ → LinkZ4 → ZMod 2) (F : LocalLinkObsG (ZMod 2)) :
    Tendsto (fun k => expectProcaBC4D (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β κ F)
      atTop (𝓝 (ghInfExpectLargeKappa β κ F)) := by
  have hMem : (β, κ) ∈ StripLargeKappa := ⟨hβ, (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans_lt hSub⟩
  set q : ℝ := Real.exp (-2 * κ + 12 * β)
  have hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2 := by
    have hPos : 0 < q := Real.exp_pos _
    nlinarith [show (2 : ℝ) ^ 36 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 20 by norm_num]
  have hFree : Tendsto (fun k => expectProca4D (L k) β κ (fun U => F.fn (extendBoxG (lo k) U (fun _ => 0))))
      atTop (𝓝 (ghInfExpectLargeKappa β κ F)) := by
    have h := (tendsto_ghExpectLargeKappa_free_and_cold hMem F).1 hExh
    simpa only [expectGH4D_localGaugeInvObs_eq_proca] using h
  have hPow0 : Tendsto (fun d : ℕ => 152 * F.bound * (F.supp.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d) atTop (𝓝 0) := by
    have hBase0 : 0 ≤ (2 : ℝ) ^ 20 * q := by positivity
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hBase0 (by linarith)).const_mul _
  rw [Metric.tendsto_atTop] at hFree ⊢; intro ε hε
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hPow0.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp (d + 2))
  obtain ⟨K₂, hK₂⟩ := hFree (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩; rw [Real.dist_eq]
  have h1 := (largeKappa_bc_diff_free_le hβ (Real.exp_nonneg _) hqSmall (Real.exp_le_exp.mpr (by linarith))
    (hEsub k) (U_bdry k) (ω_ext k) F (hK₁ k (le_trans (le_max_left _ _) hk))
    (fun A hA R _ hSep => by
      have hDisjAR : Disjoint A R := Finset.disjoint_left.mpr fun e ha hr => hSep e ha e hr (linkAdjZ4_refl e)
      have hDisjAB : Disjoint A ((E_bdry k).filter (fun e => U_bdry k e = 1) |>.map (shiftedEmbedLink4D (lo k))) :=
        Finset.disjoint_left.mpr fun e ha heB => by
          rcases Finset.mem_map.mp heB with ⟨e₀, he₀, rfl⟩
          exact (Finset.mem_sdiff.mp (hA ha)).2 (Finset.mem_map.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩)
      exact boxDefectWeight_bc_split _ hβ κ hDisjAR hDisjAB)).trans_lt (hd d le_rfl)
  have h2 := hK₂ k (le_trans (le_max_right _ _) hk); rw [Real.dist_eq] at h2
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

/-- **Exact Overlap Agreement of Infinite-Volume Expectations:** On `StripSmallBeta ∩ StripLargeKappa`,
`ghInfExpectLargeKappa` and `ghInfExpectSmallBeta` agree identically on EVERY local observable `F`. -/
theorem ghInfExpectLargeKappa_eq_smallBeta {β κ : ℝ}
    (h1 : (β, κ) ∈ StripSmallBeta) (h2 : (β, κ) ∈ StripLargeKappa) (F : LocalLinkObsG (ZMod 2)) :
    ghInfExpectLargeKappa β κ F = ghInfExpectSmallBeta β κ F := by
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun _ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp [centeredBox]; omega⟩,
     fun _ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp [centeredBox]; omega⟩⟩
  exact tendsto_nhds_unique ((tendsto_ghExpectLargeKappa_free_and_cold h2 F).1 hCentExh)
    ((tendsto_ghExpectSmallBeta_free_bc_torus_and_dlr h1 F).1 hCentExh)

/-- **Uniform-in-`β ≥ 0` Exponential Clustering on `StripLargeKappa`:**
For ALL `(β, κ) ∈ StripLargeKappa` and ALL bounded continuous local observables `A, B`, truncated
correlations decay exponentially with rate `≥ -log(2^20 exp(-2κ)) > 1` (hence uniformly `m ≥ 1`). -/
theorem ghConnCorrLargeKappa_exp_decay {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa)
    (A B : LocalLinkObsG (ZMod 2)) :
    |ghInfExpectLargeKappa β κ (localLinkObsMul A B) -
      ghInfExpectLargeKappa β κ A * ghInfExpectLargeKappa β κ B| ≤
      152 * A.bound * B.bound * (A.supp.card : ℝ) *
        ((2 : ℝ) ^ 20 * Real.exp (-2 * κ)) ^ (linkSetDistZ4 A.supp B.supp - 1) := by
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun _ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp [centeredBox]; omega⟩,
     fun _ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp [centeredBox]; omega⟩⟩
  have hLA : Tendsto (fun n => expectProca4D (centeredBox n).L β κ (fun U => A.fn (extendBoxG (centeredBox n).lo U (fun _ => 0))))
      atTop (𝓝 (ghInfExpectLargeKappa β κ A)) := by
    simpa only [expectGH4D_localGaugeInvObs_eq_proca] using (tendsto_ghExpectLargeKappa_free_and_cold hMem A).1 hCentExh
  have hLB : Tendsto (fun n => expectProca4D (centeredBox n).L β κ (fun U => B.fn (extendBoxG (centeredBox n).lo U (fun _ => 0))))
      atTop (𝓝 (ghInfExpectLargeKappa β κ B)) := by
    simpa only [expectGH4D_localGaugeInvObs_eq_proca] using (tendsto_ghExpectLargeKappa_free_and_cold hMem B).1 hCentExh
  have hLAB : Tendsto (fun n => expectProca4D (centeredBox n).L β κ
      (fun U => (localLinkObsMul A B).fn (extendBoxG (centeredBox n).lo U (fun _ => 0))))
      atTop (𝓝 (ghInfExpectLargeKappa β κ (localLinkObsMul A B))) := by
    simpa only [expectGH4D_localGaugeInvObs_eq_proca] using
      (tendsto_ghExpectLargeKappa_free_and_cold hMem (localLinkObsMul A B)).1 hCentExh
  refine le_of_tendsto ((hLAB.sub (hLA.mul hLB)).abs) (Eventually.of_forall fun n => ?_)
  rw [expectProca4D_eq_ambient_defect (centeredBox n).lo (centeredBox n).L β κ (localLinkObsMul A B),
      expectProca4D_eq_ambient_defect (centeredBox n).lo (centeredBox n).L β κ A,
      expectProca4D_eq_ambient_defect (centeredBox n).lo (centeredBox n).L β κ B]
  exact abs_defectConnCorr_le A.bound_nonneg B.bound_nonneg (Real.exp_nonneg _) (largeKappa_q_bound hMem)
    (fun D _ => boxDefectWeight_pos _ _ _ D)
    (fun _ _ _ _ hSep => boxDefectWeight_union_separated _ _ _ hSep)
    (fun D _ => boxDefectWeight_le_exp_neg_two_kappa _ hMem.1 κ D)
    (fun D => A.abs_le_bound _) (fun D => B.abs_le_bound _)
    (fun _ _ h => evalObsOnDefects_dep A h) (fun _ _ h => evalObsOnDefects_dep B h)

/-- Uniform mass-gap `m = 1` exponential clustering bound across ALL `(β, κ) ∈ StripLargeKappa`,
with prefactor independent of `(β, κ)`. -/
theorem ghConnCorrLargeKappa_uniform_gap_one {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa)
    (A B : LocalLinkObsG (ZMod 2)) :
    |ghInfExpectLargeKappa β κ (localLinkObsMul A B) -
      ghInfExpectLargeKappa β κ A * ghInfExpectLargeKappa β κ B| ≤
      152 * Real.exp 1 * A.bound * B.bound * (A.supp.card : ℝ) *
        Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ)) := by
  have h1 := ghConnCorrLargeKappa_exp_decay hMem A B
  set r : ℝ := (2 : ℝ) ^ 20 * Real.exp (-2 * κ)
  have hrLe : r ≤ Real.exp (-1) := by
    have hE1 : Real.exp 1 ≤ (2 : ℝ) ^ 16 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hProd : r * Real.exp 1 ≤ 1 := by
      calc r * Real.exp 1 ≤ r * (2 : ℝ) ^ 16 := mul_le_mul_of_nonneg_left hE1 (by positivity)
        _ = (2 : ℝ) ^ 36 * Real.exp (-2 * κ) := by simp only [r]; ring
        _ ≤ 1 := hMem.2.le
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
    exact hProd
  set d := linkSetDistZ4 A.supp B.supp
  have hPowLe : r ^ (d - 1) ≤ Real.exp 1 * Real.exp (-(d : ℝ)) := by
    calc r ^ (d - 1) ≤ (Real.exp (-1)) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hrLe _
      _ = Real.exp (-((d - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (1 + -(d : ℝ)) := Real.exp_le_exp.mpr (by
          by_cases hd : d = 0
          · rw [hd]; simp
          · have h1d : 1 ≤ d := Nat.pos_of_ne_zero hd
            rw [Nat.cast_sub h1d, Nat.cast_one]; linarith)
      _ = Real.exp 1 * Real.exp (-(d : ℝ)) := Real.exp_add 1 _
  calc _ ≤ 152 * A.bound * B.bound * (A.supp.card : ℝ) * (Real.exp 1 * Real.exp (-(d : ℝ))) :=
        h1.trans (mul_le_mul_of_nonneg_left hPowLe (by
          have := A.bound_nonneg; have := B.bound_nonneg; positivity))
    _ = 152 * Real.exp 1 * A.bound * B.bound * (A.supp.card : ℝ) * Real.exp (-(d : ℝ)) := by ring

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
