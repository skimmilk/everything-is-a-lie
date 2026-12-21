/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.FradkinShenker.SUNBase

/-!
# 4D `SU(N)` Product-Link Polymer Engine, Dynamical Adjoint Area Law & Real Kotecký–Preiss Positivity

Builds on `FradkinShenkerSUNBase` to prove:
1. **Generic Product-Link Polymer Expansion & `N`-Uniform Kotecký–Preiss Convergence:**
   for any single-link probability measure `ν` on `CompactSU N`,
   `partitionFn4D_prod_eq_polymerZ` and `koteckyPreissCond_suN_4d_prod`.
2. **Volume-Uniform Strong-Coupling Wilson Area Law Survival with Dynamical Adjoint Higgs:**
   `wilsonExpectAdjGH4D_area_law_uniform` — for every `N ≥ 2` (including `SU(3)`), every
   `β ∈ InStrongCouplingWindow`, every `κ_adj ∈ ℝ` (arbitrarily large!), every finite 4D box `L`,
   and every `1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`:
   `‖wilsonExpectAdjGH4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤ exp(-suNCoupledStringTension β * (R * T))`.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerSUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm
  rectLoopEdges4D card_rectLoopEdges4D_le bdryClusters4D forbiddenPolymers4D validExt4D
  frontierClusters4D plaqSetEdges plaqSharesEdge4D_refl plaqSharesEdge4D_symm
  components4D components4D_mem_valid biUnion_components4D components4D_biUnion
  mem_PolymerBox4D mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff mem_frontierClusters4D_iff
  card_frontierClusters4D_le geom_sum_range_le' sum_biUnion_le_of_nonneg)
noncomputable section

private abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Generic Product-Link Polymer Engine -/

section ProductPolymerEngine
variable {L : Fin 4 → ℕ}

def polymerActivity4D_prod (N : ℕ) (ν : Measure (CompactSU N)) (β : ℝ) (γ : Finset (Plaq4D' L)) : ℝ :=
  ∫ U, (∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)) ∂(μProdLink4D N L ν)

def polymerActivity4DC_prod (N : ℕ) (ν : Measure (CompactSU N)) (β : ℝ) (γ : Finset (Plaq4D' L)) : ℂ :=
  (polymerActivity4D_prod N ν β γ : ℂ)

def wilsonClusterInt4D_prod (N : ℕ) (ν : Measure (CompactSU N)) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) (C₀ : Finset (Plaq4D' L)) : ℂ :=
  ∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ)) ∂(μProdLink4D N L ν)

theorem abs_polymerActivity4D_prod_le {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : 0 ≤ β) (γ : Finset (Plaq4D' L)) :
    |polymerActivity4D_prod N ν β γ| ≤ (Real.exp (2 * β) - 1) ^ γ.card := by
  have hint := (continuous_finsetProd γ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)).integrable_of_hasCompactSupport
    (μ := μProdLink4D N L ν) (HasCompactSupport.of_compactSpace _)
  calc |polymerActivity4D_prod N ν β γ|
      = ‖∫ U, (∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)) ∂(μProdLink4D N L ν)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p)‖ ∂(μProdLink4D N L ν) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ γ.card ∂(μProdLink4D N L ν) :=
        integral_mono hint.norm (integrable_const _) fun U => by
          rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ (plaqHol4D N U p)
    _ = (Real.exp (2 * β) - 1) ^ γ.card := by simp

theorem integral_prod_plaqPerturb_prod_eq {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    (β : ℝ) {Γ : Finset (Finset (Plaq4D' L))}
    (hΓ : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L))) :
    ∫ U, (∏ p ∈ Γ.biUnion id, plaqPerturb N β (plaqHol4D N U p)) ∂(μProdLink4D N L ν) =
      ∏ γ ∈ Γ, polymerActivity4D_prod N ν β γ := by
  have hComp := (Finset.mem_filter.mp hΓ).2
  have hDisjPlaq : Set.PairwiseDisjoint (Γ : Set (Finset (Plaq4D' L))) id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, plaqSharesEdge4D_refl p⟩)
  have hDisjEdge : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (plaqSetEdges γ₁) (plaqSetEdges γ₂) :=
    fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, ⟨e, hep, heq⟩⟩)
  simp_rw [Finset.prod_biUnion hDisjPlaq]
  exact integral_prod_of_pairwise_disjoint_linkDeps_prod Γ plaqSetEdges
    (fun γ U => ∏ p ∈ γ, plaqPerturb N β (plaqHol4D N U p))
    (fun γ _ U V hUV => Finset.prod_congr rfl fun p hp =>
      congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))
    hDisjEdge

theorem partitionFn4D_prod_eq_polymerZ {N : ℕ} (ν : Measure (CompactSU N)) [IsProbabilityMeasure ν]
    (L : Fin 4 → ℕ) (β : ℝ) :
    ((∫ U, boltzmann4D N β U ∂(μProdLink4D N L ν) : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
        polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L) := by
  have hSum : (∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset,
        ∫ U, (∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) ∂(μProdLink4D N L ν)) =
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)),
        ∏ γ ∈ Γ, polymerActivity4D_prod N ν β γ := by
    refine Finset.sum_nbij' (fun S => components4D S) (fun Γ => Γ.biUnion id)
      (fun S _ => components4D_mem_valid S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S _ => biUnion_components4D S) (fun Γ hΓ => components4D_biUnion hΓ) fun S _ => ?_
    have hEq := integral_prod_plaqPerturb_prod_eq (ν := ν) β (components4D_mem_valid S)
    rwa [biUnion_components4D] at hEq
  have hReal : ∫ U, boltzmann4D N β U ∂(μProdLink4D N L ν) =
      (linkPartition N β) ^ Fintype.card (Plaq4D' L) *
        ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)),
          ∏ γ ∈ Γ, polymerActivity4D_prod N ν β γ := by
    simp_rw [boltzmann4D_eq_linkPartition_mul_sum]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) fun S _ =>
      (continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), hSum]
  have hCast : ((∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)),
        ∏ γ ∈ Γ, polymerActivity4D_prod N ν β γ : ℝ) : ℂ) =
      polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L) := by
    rw [polymerZ, Complex.ofReal_sum]
    refine Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => ?_
    rw [Complex.ofReal_prod]; simp only [polymerActivity4DC_prod]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, hCast]

theorem pinned_polymer_sum_le_prod {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hu1 : (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1) < 1) (q₀ : Plaq4D' L) :
    ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
      ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) ≤
        2 * (((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) /
          (1 - (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1))) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β
  set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Plaq4D' L)
  have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
    exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
      mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierClusters4D {q₀} m) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) ≤ 2 * u ^ m := fun m _ => by
    calc ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ)
        ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := Finset.sum_le_sum fun γ' hγ' => by
          rw [← (mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC_prod, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Real.exp_nat_mul, mul_one]
          exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_prod_le hβ γ') (Real.exp_nonneg _)
      _ = ((frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := by simp
      _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m := mul_le_mul_of_nonneg_right (by
          have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L)); simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc) (by positivity)
      _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
  have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
    by_cases hM : 1 ≤ M
    · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm ⊢; omega⟩) (fun k _ => by rw [pow_succ'])).symm
      rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 M) hu0
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
  calc ∑ γ' ∈ P₀, ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ)
      ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m), ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) := Finset.sum_biUnion hDisjM
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
    _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)

theorem koteckyPreissCond_suN_4d_prod {N : ℕ} (ν : Measure (CompactSU N)) [IsProbabilityMeasure ν]
    (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissCond (@incompat4D L) (polymerActivity4DC_prod N ν β)
      (fun γ => (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun γ hγ => ?_⟩
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
        (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p
    · subst hEq; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc ∑ γ' ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) γ, ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ)
      ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) :=
        sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
                ‖polymerActivity4DC_prod N ν β γ'‖ * Real.exp (γ'.card : ℝ)
            ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) :=
              Finset.sum_le_sum fun q₀ _ => pinned_polymer_sum_le_prod L hβ hu1 q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p))))
              (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

end ProductPolymerEngine

/-! ### 2. Volume-Uniform Strong-Coupling Wilson Area Law Survival with Dynamical Adjoint Higgs -/

section AdjointAreaLaw
variable {L : Fin 4 → ℕ}

lemma measurePreserving_mul_center_adj {N : ℕ} (hN : 2 ≤ N) (κ_adj : ℝ) :
    MeasurePreserving (fun u : CompactSU N => suNCenterGen N hN * u)
      (adjTiltedLinkMeasure N κ_adj) (adjTiltedLinkMeasure N κ_adj) := by
  have hm : Measurable (fun u : CompactSU N => suNCenterGen N hN * u) :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, adjTiltedLinkMeasure, densityLinkMeasure,
    withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs]
  have hcomp := (measurePreserving_mul_left (suNHaarMeasure N) (suNCenterGen N hN)).lintegral_comp_emb
    (MeasurableEquiv.mulLeft (suNCenterGen N hN)).measurableEmbedding
    (s.indicator (fun v => ENNReal.ofReal (adjLinkWeight N κ_adj v / adjLinkPartition N κ_adj)))
  rw [← hcomp]
  refine lintegral_congr fun u => ?_
  by_cases hu : suNCenterGen N hN * u ∈ s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ (fun u => suNCenterGen N hN * u) ⁻¹' s from hu),
      adjLinkWeight_centerGen_mul hN]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show u ∉ (fun u => suNCenterGen N hN * u) ⁻¹' s from hu)]

private lemma bdryComp_mem_and_disj {B : Finset (Link4D L)} :
    (∀ S : Finset (Plaq4D' L), bdryComponent4D B S ∈ bdryClusters4D B) ∧
    (∀ {C₀ S' : Finset (Plaq4D' L)}, C₀ ∈ bdryClusters4D B →
      (∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p) → (∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) →
      bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S') := by
  have hmem : ∀ {S : Finset (Plaq4D' L)} {x : Plaq4D' L},
      x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
  refine ⟨fun S => mem_bdryClusters4D_iff.mpr fun q hq => by
      rcases hmem.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
      refine ⟨r, hmem.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
      induction hrq with
      | refl => exact .refl
      | @tail a b hra hab ih => exact ih.tail ⟨hmem.mpr ⟨hab.1, r, hrS, hrB, hra⟩, hmem.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩,
    fun {C₀ S'} hC₀ hNoB hNoC => ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩⟩
  ext q; rw [hmem]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih => exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

private lemma wilsonNum4D_prod_eq_sum_bdryClusters {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) :
    (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) ∂(μProdLink4D N L ν)) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
        ∑ C₀ ∈ bdryClusters4D (rectLoopEdges4D hR hT y₀ z₀),
          wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ *
            polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β)
              (PolymerBox4D L \ forbiddenPolymers4D (rectLoopEdges4D hR hT y₀ z₀) C₀) := by
  set B := rectLoopEdges4D hR hT y₀ z₀
  have hmemB : ∀ {S : Finset (Plaq4D' L)} {x : Plaq4D' L},
      x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
  simp_rw [show ∀ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
        ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset,
          wilsonLoop4D N hR hT y₀ z₀ U * ∏ p ∈ S, (plaqPerturb N β (plaqHol4D N U p) : ℂ) from fun U => by
    rw [boltzmann4D_eq_linkPartition_mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, mul_left_comm, Finset.mul_sum]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun S _ => by rw [Complex.ofReal_prod])]
  rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
    (f := fun S U => wilsonLoop4D N hR hT y₀ z₀ U * ∏ p ∈ S, (plaqPerturb N β (plaqHol4D N U p) : ℂ)) fun S _ =>
    ((continuous_wilsonLoop4D N hR hT y₀ z₀).mul (continuous_finsetProd S fun p _ =>
      Complex.continuous_ofReal.comp ((continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  refine congrArg (_ * ·) ?_
  have hZeq : ∀ C₀ ∈ bdryClusters4D B,
      polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) =
        ∑ Γ ∈ validExt4D B C₀, ∏ γ ∈ Γ, polymerActivity4DC_prod N ν β γ := fun C₀ _ => by
    rw [polymerZ]; exact Finset.sum_congr (by classical ext Γ; simp [validExt4D, B]) fun _ _ => rfl
  rw [Finset.sum_congr rfl fun C₀ hC₀ => congrArg (_ * ·) (hZeq C₀ hC₀)]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B)
    (f := fun x => wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β x.1 * ∏ γ ∈ x.2, polymerActivity4DC_prod N ν β γ)]
  refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩)
    (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
  · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩
    rw [Finset.mem_powerset] at hSub
    refine Finset.mem_sigma.mpr ⟨bdryComp_mem_and_disj.1 S, by classical
      simp only [validExt4D, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff]
      exact ⟨fun γ hγ => ⟨hSub hγ, fun hForb => by
        rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
        · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
          exact (Finset.mem_sdiff.mp hpS').2 (hmemB.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
          rcases hmemB.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (hmemB.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)⟩, hComp⟩⟩
  · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset fun _ hx => (hmemB.mp hx).1
  · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩
    have hΓ' : (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by
      classical simpa [validExt4D, Finset.subset_iff] using hΓ
    have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hΓ'.1 γ hγ).1, hΓ'.2⟩
    obtain ⟨hBC, hDisj⟩ := bdryComp_mem_and_disj.2 (S' := Γ.biUnion id) hC₀
      (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hΓ'.1 γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hΓ'.1 γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
      (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hΓ'.1 γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hΓ'.1 γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
    refine Sigma.ext hBC (heq_of_eq ?_)
    change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
    rw [show bdryComponent4D B (C₀ ∪ Γ.biUnion id) = C₀ from hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
  · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀; have hCsub : C₀ ⊆ S := fun _ hx => (hmemB.mp hx).1
    have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
      · exact (Finset.mem_sdiff.mp hpS').2 (hmemB.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases hmemB.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (hmemB.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
    simp_rw [show ∀ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * (∏ p ∈ S, (plaqPerturb N β (plaqHol4D N U p) : ℂ)) =
        (wilsonLoop4D N hR hT y₀ z₀ U * ∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ)) *
          ∏ p ∈ S', (plaqPerturb N β (plaqHol4D N U p) : ℂ) from fun U => by
      rw [← Finset.union_sdiff_of_subset hCsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
    rw [integral_mul_of_disjoint_linkDeps_prod (B ∪ plaqSetEdges C₀)
      (f := fun U => wilsonLoop4D N hR hT y₀ z₀ U * ∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ))
      (g := fun U => ∏ p ∈ S', (plaqPerturb N β (plaqHol4D N U p) : ℂ))
      (fun U V hUV => by rw [wilsonLoop4D_eq_of_eq_on_edges N hR hT y₀ z₀ fun e he => hUV e (Finset.mem_union_left _ he)]
                         exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb N β x : ℂ)) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
      (fun U V hUV => Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb N β x : ℂ)) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))]
    have hAct := integral_prod_plaqPerturb_prod_eq (ν := ν) β (components4D_mem_valid S'); rw [biUnion_components4D] at hAct
    have hActC : ∫ U, (∏ p ∈ S', (plaqPerturb N β (plaqHol4D N U p) : ℂ)) ∂(μProdLink4D N L ν) =
        ∏ γ ∈ components4D S', polymerActivity4DC_prod N ν β γ := by
      rw [show (fun U => ∏ p ∈ S', (plaqPerturb N β (plaqHol4D N U p) : ℂ)) = fun U => ((∏ p ∈ S', plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) from funext fun U => (Complex.ofReal_prod _ _).symm,
        show (∫ U, ((∏ p ∈ S', plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) ∂(μProdLink4D N L ν)) = ((∫ U, (∏ p ∈ S', plaqPerturb N β (plaqHol4D N U p)) ∂(μProdLink4D N L ν) : ℝ) : ℂ) from integral_ofReal,
        hAct, Complex.ofReal_prod]; rfl
    exact congrArg (_ * ·) hActC

/-- **Volume-Uniform Strong-Coupling Wilson Area Law Survival with Dynamical Adjoint Higgs:**
For EVERY `N ≥ 2` (incl. `SU(3)`), EVERY `β ∈ InStrongCouplingWindow`, EVERY `κ_adj ∈ ℝ`,
EVERY finite 4D box `L`, and EVERY `1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`:
`‖⟨W_{R × T}⟩_adj(L, β, κ_adj)‖ ≤ exp(-suNCoupledStringTension β * (R * T))`. -/
theorem wilsonExpectAdjGH4D_area_law_uniform {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hW : InStrongCouplingWindow β)
    (κ_adj : ℝ) (L : Fin 4 → ℕ) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ‖wilsonExpectAdjGH4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤
      Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) := by
  classical
  rw [(suN_adjGaugeHiggs_unitary_gauge N L β κ_adj).2 R T hR hT y₀ z₀]
  set ν := adjTiltedLinkMeasure N κ_adj
  have hRatio : wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj =
      (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) ∂(μProdLink4D N L ν)) /
        ((∫ U, boltzmann4D N β U ∂(μProdLink4D N L ν) : ℝ) : ℂ) := by
    have hZpos : (adjLinkPartition N κ_adj) ^ Fintype.card (Link4D L) ≠ 0 :=
      pow_ne_zero _ (adjLinkPartition_pos N κ_adj).ne'
    have hNum := integral_μProdLink4D_density_eq (L := L) (adjLinkPartition N κ_adj)
      (continuous_adjLinkWeight N κ_adj) (fun u => (adjLinkWeight_pos N κ_adj u).le) rfl
      (adjLinkPartition_pos N κ_adj) (fun U => wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ))
    have hDen := integral_μProdLink4D_density_eq (L := L) (adjLinkPartition N κ_adj)
      (continuous_adjLinkWeight N κ_adj) (fun u => (adjLinkWeight_pos N κ_adj u).le) rfl
      (adjLinkPartition_pos N κ_adj) (fun U => boltzmann4D N β U)
    rw [show ν = densityLinkMeasure N (adjLinkWeight N κ_adj) (adjLinkPartition N κ_adj) from rfl, hNum, hDen]
    unfold wilsonExpectAdjProca4D partitionFnAdjProca4D boltzmannAdjProca4D adjProcaLinkWeight4D
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hSwapN : ∀ U : Config4D N L,
        ((∏ e : Link4D L, adjLinkWeight N κ_adj (U e) : ℝ) : ℂ) * (wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ)) =
          wilsonLoop4D N hR hT y₀ z₀ U * ((boltzmann4D N β U * ∏ e : Link4D L, adjLinkWeight N κ_adj (U e) : ℝ) : ℂ) :=
      fun U => by push_cast; ring
    have hSwapD : ∀ U : Config4D N L, (∏ e : Link4D L, adjLinkWeight N κ_adj (U e)) * boltzmann4D N β U =
        boltzmann4D N β U * ∏ e : Link4D L, adjLinkWeight N κ_adj (U e) := fun U => mul_comm _ _
    have hZposC : (((adjLinkPartition N κ_adj : ℂ) ^ Fintype.card (Link4D L))⁻¹) ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (adjLinkPartition_pos N κ_adj).ne'))
    simp_rw [hSwapN, hSwapD]
    rw [mul_div_mul_left _ _ hZposC]; simp only [Complex.ofReal_mul]
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1); have hu0 : 0 ≤ u := by positivity
  have hSmall : 84 * u ≤ 1 := by
    have hExp4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hq : ((2 : ℝ) ^ 25 * Real.exp 4) * u < 1 :=
      (show (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1) = ((2 : ℝ) ^ 25 * Real.exp 4) * u by
        simp only [u]; rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; ring) ▸ hW.2
    have h84 : (84 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 4 := by nlinarith [show (84 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 1) he2β]
  have hKP := koteckyPreissCond_suN_4d_prod ν L hβ hSmall
  set B := rectLoopEdges4D hR hT y₀ z₀; set F := B.biUnion incidentPlaqs4D; set M := Fintype.card (Plaq4D' L)
  have hBcard : B.card ≤ 2 * (R + T) := card_rectLoopEdges4D_le hR hT y₀ z₀
  have hFcard : F.card ≤ 12 * (R + T) := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hFlipMP : ∀ i j : ℕ, MeasurePreserving (centerFlipEquiv4D (L := L) N hN i j) (μProdLink4D N L ν) (μProdLink4D N L ν) :=
    fun i j => measurePreserving_pi _ _ (f := fun (e : Link4D L) (u : CompactSU N) =>
        if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then suNCenterGen N hN * u else u) fun e => by
      by_cases h : e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j
      · simp only [if_pos h]; exact measurePreserving_mul_center_adj hN κ_adj
      · simp only [if_neg h]; exact MeasurePreserving.id ν
  have hArea : ∀ {C₀ : Finset (Plaq4D' L)}, wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ ≠ 0 → R * T ≤ C₀.card := fun {C₀} hne => by
    have hMiss0 : ∀ (i : Fin R) (j : Fin T),
        (∀ p ∈ C₀, ¬ (p.1 = 0 ∧ p.2.1 = 3 ∧ (p.2.2.1 0).1 = i.1 ∧ (p.2.2.1 3).1 = j.1)) →
        wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ = 0 := fun i j hMiss => by
      have hInv := (hFlipMP i.1 j.1).integral_comp'
        (g := fun U => wilsonLoop4D N hR hT y₀ z₀ U * ∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ))
      have hPhase : ∫ U, wilsonLoop4D N hR hT y₀ z₀ (centerFlip4D N hN i.1 j.1 U) *
          (∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N (centerFlip4D N hN i.1 j.1 U) p) : ℂ)) ∂(μProdLink4D N L ν) =
          suNCenterPhase N * wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ := by
        rw [wilsonClusterInt4D_prod, ← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only; rw [wilsonLoop4D_centerFlip4D hN hR hT y₀ z₀ i j U, Finset.prod_congr rfl fun p hp =>
          congrArg (fun x => (plaqPerturb N β x : ℂ)) (plaqHol4D_centerFlip4D_eq hN i.1 j.1 U (hMiss p hp)), mul_assoc]
      rw [show (centerFlipEquiv4D N hN i.1 j.1 : Config4D N L → Config4D N L) = centerFlip4D N hN i.1 j.1 from rfl,
        hPhase, ← wilsonClusterInt4D_prod] at hInv
      exact (mul_eq_zero.mp (show (suNCenterPhase N - 1) * wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ = 0 by linear_combination hInv)).resolve_left
        (sub_ne_zero.mpr (suNCenterPhase_ne_one hN))
    have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ C₀, (p.2.2.1 0).1 = ab.1.1 ∧ (p.2.2.1 3).1 = ab.2.1 := fun ⟨i, j⟩ => by
      by_contra hNo; push Not at hNo; exact hne (hMiss0 i j fun p hp h => hNo p hp h.2.2.1 h.2.2.2)
    let f : Fin R × Fin T → Plaq4D' L := fun ab => Classical.choose (hHit ab)
    have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
      have h1 := (Classical.choose_spec (hHit (i₁, j₁))).2; have h2 := (Classical.choose_spec (hHit (i₂, j₂))).2
      have hEq' : Classical.choose (hHit (i₁, j₁)) = Classical.choose (hHit (i₂, j₂)) := hEq
      exact Prod.ext (Fin.ext (by rw [← h1.1, hEq', h2.1])) (Fin.ext (by rw [← h1.2, hEq', h2.2]))
    simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hHit ab)).1) hInj
  have hClusterBound : ∀ C₀ : Finset (Plaq4D' L),
      ‖wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀‖ ≤ (Real.exp (2 * β) - 1) ^ C₀.card := fun C₀ => by
    have hint := ((continuous_wilsonLoop4D N hR hT y₀ z₀).mul (continuous_finsetProd C₀ fun p _ =>
      Complex.continuous_ofReal.comp ((continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)))).integrable_of_hasCompactSupport
        (μ := μProdLink4D N L ν) (HasCompactSupport.of_compactSpace _)
    unfold wilsonClusterInt4D_prod
    calc ‖∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ)) ∂(μProdLink4D N L ν)‖
        ≤ ∫ U, ‖wilsonLoop4D N hR hT y₀ z₀ U * (∏ p ∈ C₀, (plaqPerturb N β (plaqHol4D N U p) : ℂ))‖ ∂(μProdLink4D N L ν) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C₀.card ∂(μProdLink4D N L ν) := integral_mono hint.norm (integrable_const _) fun U => by
          rw [norm_mul, norm_prod]
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_wilsonLoop4D_le_one N hR hT y₀ z₀ U)).trans ?_
          rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_plaqPerturb_le N hβ (plaqHol4D N U p)
      _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp
  have hForbBound : ∀ C₀ : Finset (Plaq4D' L),
      ‖polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
          polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L)‖ ≤
        Real.exp ((B.card : ℝ) + (C₀.card : ℝ)) := fun C₀ => by
    have hSubF : forbiddenPolymers4D B C₀ ⊆ PolymerBox4D L := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
    have hSingle : ∀ q : Plaq4D' L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q},
        ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun q => by
      simpa using hKP.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
    let touchE : Link4D L → Finset (Finset (Plaq4D' L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
    have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun e => by
      by_cases hEmp : (touchE e).Nonempty
      · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
        have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
          rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
          exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
    have hCover : forbiddenPolymers4D B C₀ ⊆ B.biUnion touchE ∪ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
      rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
    have hnn : ∀ γ : Finset (Plaq4D' L), 0 ≤ ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have hSumLe : ∑ γ ∈ forbiddenPolymers4D B C₀, ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) ≤ (B.card : ℝ) + (C₀.card : ℝ) := by
      have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C₀.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) (f := fun γ => ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ))
      have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) := Finset.sum_nonneg fun γ _ => hnn γ
      have hB : ∑ γ ∈ B.biUnion touchE, ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) ≤ (B.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
      have hC : ∑ γ ∈ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC_prod N ν β γ‖ * Real.exp (γ.card : ℝ) ≤ (C₀.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)
    exact (polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP hSubF).trans (Real.exp_le_exp.mpr hSumLe)
  have hDecomp : wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj =
      ∑ C₀ ∈ bdryClusters4D B, wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ *
        (polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
          polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L)) := by
    have hc0ne : ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
    rw [hRatio, wilsonNum4D_prod_eq_sum_bdryClusters, partitionFn4D_prod_eq_polymerZ,
      mul_div_mul_left _ _ hc0ne, Finset.sum_div]
    exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _
  have hMain : ‖wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤
      ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card),
        (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) := by
    rw [hDecomp]
    refine ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)).trans ?_
    rw [show ∑ C₀ ∈ bdryClusters4D B, ‖wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀‖ *
        ‖polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
          polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L)‖ =
      ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card),
        ‖wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀‖ *
          ‖polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
            polymerZ (@incompat4D L) (polymerActivity4DC_prod N ν β) (PolymerBox4D L)‖ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C₀ _ => ?_
      by_cases hA : R * T ≤ C₀.card
      · rw [if_pos hA]
      · rw [if_neg hA, show wilsonClusterInt4D_prod N ν hR hT y₀ z₀ β C₀ = 0 from by by_contra hne; exact hA (hArea hne)]; simp]
    exact Finset.sum_le_sum fun C₀ _ => by
      have hBcast : (B.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by exact_mod_cast hBcard
      exact mul_le_mul (hClusterBound C₀) ((hForbBound C₀).trans (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _) (pow_nonneg he2β.le _)
  have hSubFC : (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card) ⊆ (Finset.Icc (R * T) M).biUnion (fun m => frontierClusters4D F m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hAr⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hAr, Finset.card_le_univ C₀⟩, mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq =>
      let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := mem_bdryClusters4D_iff.mp hBC q hq
      ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc (R * T) M : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  have hGeom : ∑ m ∈ Finset.Icc (R * T) M, u ^ m ≤ 2 * u ^ (R * T) := by
    by_cases hLe : R * T ≤ M
    · have hRe : ∑ m ∈ Finset.Icc (R * T) M, u ^ m = u ^ (R * T) * ∑ k ∈ Finset.range (M + 1 - R * T), u ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => R * T + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - R * T, by simp at hm ⊢; omega, by simp at hm ⊢; omega⟩) (fun k _ => by rw [pow_add])).symm
      have h1 : (∑ k ∈ Finset.range (M + 1 - R * T), u ^ k) ≤ 2 := (geom_sum_range_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      rw [hRe]; nlinarith [pow_nonneg hu0 (R * T)]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2
  have hP0_ge : 1 ≤ P₀ := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
  have hSumBound : ‖wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := by
    refine ((hMain.trans (Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β.le _) (Real.exp_nonneg _))).trans_eq (Finset.sum_biUnion hDisjM)).trans ?_
    calc ∑ m ∈ Finset.Icc (R * T) M, ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
        ≤ ∑ m ∈ Finset.Icc (R * T) M, P₀ ^ (R + T) * u ^ m := Finset.sum_le_sum fun m _ => by
          calc ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
              = ((frontierClusters4D F m).card : ℝ) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
                rw [(mem_frontierClusters4D_iff.mp hC₀).1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, mul_comm ((R + T : ℕ) : ℝ) 2]; ring
            _ ≤ (((2 : ℝ) ^ 12) ^ (R + T) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := mul_le_mul_of_nonneg_right (by
                have hc : (frontierClusters4D F m).card ≤ (2 ^ 12) ^ (R + T) * (2 ^ 20) ^ m := by
                  rw [← pow_mul]; exact (card_frontierClusters4D_le m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard))
                exact_mod_cast hc) (by positivity)
            _ = P₀ ^ (R + T) * u ^ m := by simp only [P₀, u]; rw [mul_pow, mul_pow, mul_pow]; ring
      _ = P₀ ^ (R + T) * ∑ m ∈ Finset.Icc (R * T) M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ P₀ ^ (R + T) * (2 * u ^ (R * T)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ = 2 * P₀ ^ (R + T) * u ^ (R * T) := by ring
  have hqPos : 0 < suNCoupledDecayBase β := mul_pos (by positivity) he2β
  have hqEq : 2 * P₀ ^ 2 * u = suNCoupledDecayBase β := by
    simp only [P₀, u, suNCoupledDecayBase]; rw [mul_pow, ← Real.exp_nat_mul, show (5 : ℝ) = ((2 : ℕ) : ℝ) * 2 + 1 by norm_num, Real.exp_add]; ring
  calc ‖wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := hSumBound
    _ ≤ (2 : ℝ) ^ (R * T) * P₀ ^ (2 * (R * T)) * u ^ (R * T) := mul_le_mul_of_nonneg_right (mul_le_mul
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_pos hR1 hT1)) (pow_le_pow_right₀ hP0_ge (by nlinarith)) (by positivity) (by positivity)) (pow_nonneg hu0 _)
    _ = (suNCoupledDecayBase β) ^ (R * T) := by rw [pow_mul P₀ 2 (R * T), ← mul_pow, ← mul_pow, hqEq]
    _ = Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) := by
        unfold suNCoupledStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]

end AdjointAreaLaw
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
