/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.PlaqLatticeBCCluster

/-!
# Uniform Exponential Boundary-Sensitivity Comparison on `PlaqLattice`

Builds on the polymer cluster expansion in `PlaqLatticeBCCluster.lean` to prove the unified
uniform exponential boundary-sensitivity theorem:

- `glExpect_diff_le_of_agree_outside`: for any two continuous local plaquette perturbations
  `η₁, η₂` satisfying `|η_i p U| ≤ ε` with `84 * (2^20 * e^3 * ε) ≤ 1` that agree outside `P_bad`,
  and any continuous local observable `f : (ℒ.Link → G) → ℝ` (`|f| ≤ 1`) depending only on
  `ℒ.plaqSetEdges P`:
  `|glExpect ℒ μ₀ η₁ f - glExpect ℒ μ₀ η₂ f| ≤ bcDiffPrefactor P.card * exp (-ℒ.plaqSetDist P P_bad)`.
- `glExpect_diff_le_of_agree_outside_bounded`: rescaled version for `|f U| ≤ M`.
- `glExpectC` and `glExpectC_diff_le_of_agree_outside_bounded`: complex-valued local observable
  version for `‖f U‖ ≤ M`.
-/

open scoped Real ENNReal BigOperators

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (polymerRatio_diff_le_metric)

noncomputable section

section DiffTheorem

variable (ℒ : PlaqLattice)
variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]

/-- **Unified Exponential Boundary-Sensitivity Bound on Any `PlaqLattice`:**
If `η₁, η₂` are continuous local plaquette perturbations with `|η_i p U| ≤ ε` satisfying
`84 * (2^20 * e^3 * ε) ≤ 1` that agree outside `P_bad`, then for EVERY continuous local observable
`f : (ℒ.Link → G) → ℝ` with `|f U| ≤ 1` depending only on `ℒ.plaqSetEdges P`:
`|glExpect ℒ μ₀ η₁ f - glExpect ℒ μ₀ η₂ f| ≤ bcDiffPrefactor P.card * exp (-ℒ.plaqSetDist P P_bad)`. -/
theorem glExpect_diff_le_of_agree_outside {η₁ η₂ : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hCont₁ : ∀ p, Continuous (η₁ p)) (hCont₂ : ∀ p, Continuous (η₂ p))
    (hDep₁ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₁ p U = η₁ p V)
    (hDep₂ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₂ p U = η₂ p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB₁ : ∀ p U, |η₁ p U| ≤ ε) (hB₂ : ∀ p U, |η₂ p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {P P_bad : Finset ℒ.Plaq} (hAgree : ∀ p, p ∉ P_bad → ∀ U, η₁ p U = η₂ p U)
    {f : GLCfg ℒ G → ℝ} (hfCont : Continuous f) (hf1 : ∀ U, |f U| ≤ 1)
    (hfDep : ∀ U V, (∀ e ∈ ℒ.plaqSetEdges P, U e = V e) → f U = f V) :
    |glExpect ℒ μ₀ η₁ f - glExpect ℒ μ₀ η₂ f| ≤
      bcDiffPrefactor P.card * Real.exp (-(ℒ.plaqSetDist P P_bad : ℝ)) := by
  classical
  have hεLt1 : ε < 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  by_cases hBad : P_bad.Nonempty
  · by_cases hP : P.Nonempty
    · have hDec₁ := koteckyPreissDecayCond_gl ℒ μ₀ η₁ hCont₁ hε0 hB₁ hSmall
      have hDec₂ := koteckyPreissDecayCond_gl ℒ μ₀ η₂ hCont₂ hε0 hB₂ hSmall
      set B := ℒ.plaqSetEdges P; set Λ := ℒ.polymers
      set A := Λ.filter fun γ => Disjoint γ P_bad
      set d : ℕ := ℒ.plaqSetDist P P_bad
      have hAsubΛ : A ⊆ Λ := Finset.filter_subset _ _
      have hActEq : ∀ γ ∈ A, glActivityC ℒ μ₀ η₁ γ = glActivityC ℒ μ₀ η₂ γ := fun γ hγ => by
        unfold glActivityC glActivity; congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => Finset.prod_congr rfl fun p hp => ?_)
        exact hAgree p (Finset.disjoint_left.mp (Finset.mem_filter.mp hγ).2 hp) U
      have hPolyEqA : ∀ S ⊆ A, polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) S = polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) S :=
        fun S hS => Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ =>
          hActEq γ (hS (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ))
      have hBcard : (B.card : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast ℒ.card_plaqSetEdges_le P
      have hPolyStep : ∀ (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
          (hDec : KoteckyPreissDecayCond ℒ.incompat (glActivityC ℒ μ₀ η) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) Λ)
          {C₀ : Finset ℒ.Plaq} (hC₀ : C₀ ∈ ℒ.bdryClusters B),
          let T := ℒ.forbiddenPolymers B C₀; let TA := T ∩ A
          ‖glPolyRatio ℒ μ₀ η B C₀ - polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) (A \ TA) / polymerZ ℒ.incompat (glActivityC ℒ μ₀ η) A‖ ≤
            3 * (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) *
              Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := fun η hDec {C₀} hC₀ => by
        intro T TA
        set z := glActivityC ℒ μ₀ η; set E := T \ A
        have hTΛ : T ⊆ Λ := fun γ hγ => (ℒ.mem_forbiddenPolymers_iff.mp hγ).1
        have hTAA : TA ⊆ A := Finset.inter_subset_right
        have hTAsubT : TA ⊆ T := Finset.inter_subset_left
        have hDisj : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAA h1)
        have hUnion : TA ∪ E = T := by
          ext γ; simp only [TA, E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun h => h.elim And.left And.left, fun hT => if hA : γ ∈ A then Or.inl ⟨hT, hA⟩ else Or.inr ⟨hT, hA⟩⟩
        have hSum3 : ∑ γ ∈ T, ‖z γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 * (P.card : ℝ) + (C₀.card : ℝ) :=
          (sum_forbidden_exp3_le_gl ℒ μ₀ η B C₀ hDec).trans (by linarith)
        have hSum1 : ∑ γ ∈ T, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤ 4 * (P.card : ℝ) + (C₀.card : ℝ) :=
          (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans hSum3
        have hDistZero : ∀ γ ∈ Λ \ A, ℒ.plaqSetDist γ P_bad = 0 := fun γ hγ => by
          rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩
          have hNotDisj : ¬ Disjoint γ P_bad := fun hD => hNotA (Finset.mem_filter.mpr ⟨hγΛ, hD⟩)
          rcases Finset.not_disjoint_iff.mp hNotDisj with ⟨p, hpγ, hpB⟩
          exact Nat.eq_zero_of_le_zero ((ℒ.plaqSetDist_le_of_mem hpγ hpB).trans_eq (ℒ.dist_self p))
        have hExpSub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
          have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
          rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
        have hP1 : ‖polymerZ ℒ.incompat z (Λ \ T) / polymerZ ℒ.incompat z Λ -
            polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ‖ ≤
            (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) *
              Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by
          have hEqS : Λ \ T = (Λ \ TA) \ E := by
            rw [← hUnion]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          have hEsub : E ⊆ Λ \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨hTΛ (Finset.mem_sdiff.mp hγ).1, fun h => (Finset.mem_sdiff.mp hγ).2 (hTAA h)⟩
          have hKP := hDec.toKoteckyPreissCond
          have hneLTA := polymerZ_ne_zero ℒ.incompat_refl (fun _ _ => ℒ.incompat_symm) (hKP.mono (A := Λ \ TA) Finset.sdiff_subset)
          rw [show polymerZ ℒ.incompat z (Λ \ T) / polymerZ ℒ.incompat z Λ - polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ =
              (polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ) *
                (polymerZ ℒ.incompat z ((Λ \ TA) \ E) / polymerZ ℒ.incompat z (Λ \ TA) - 1) by rw [← hEqS]; field_simp [hneLTA], norm_mul]
          have hR1 := polymerZ_sdiff_ratio_le ℒ.incompat_refl (fun _ _ => ℒ.incompat_symm) hKP (hTAsubT.trans hTΛ)
          have hR2 := (polymerZ_sdiff_ratio_sub_one_le ℒ.incompat_refl (fun _ _ => ℒ.incompat_symm) (hKP.mono (A := Λ \ TA) Finset.sdiff_subset) hEsub).trans (hExpSub _)
          have hSumE : ∑ γ ∈ E, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤ (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by
            calc _ ≤ Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * ∑ γ ∈ E, ‖z γ‖ * Real.exp (3 * (γ.card : ℝ)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
                  have hTγ := (Finset.mem_sdiff.mp hγ).1
                  have hD0 := hDistZero γ (Finset.mem_sdiff.mpr ⟨hTΛ hTγ, (Finset.mem_sdiff.mp hγ).2⟩)
                  have hDist := ℒ.plaqSetDist_le_of_mem_forbidden hBad hC₀ hTγ
                  rw [hD0, add_zero] at hDist
                  have hDR : (d : ℝ) ≤ (C₀.card : ℝ) + (γ.card : ℝ) := by exact_mod_cast hDist
                  have hExpLe : Real.exp (γ.card : ℝ) ≤ Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * Real.exp (3 * (γ.card : ℝ)) := by
                    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])
                  exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
              _ ≤ Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * ∑ γ ∈ T, ‖z γ‖ * Real.exp (3 * (γ.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
              _ ≤ (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ) + (C₀.card : ℝ))]
          have hExpComb : Real.exp (∑ γ ∈ TA, ‖z γ‖ * Real.exp (γ.card : ℝ)) * Real.exp (∑ γ ∈ E, ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤
              Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) := by
            rw [← Real.exp_add, ← Finset.sum_union hDisj, hUnion]; exact Real.exp_le_exp.mpr hSum1
          have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
          calc _ ≤ (∑ γ ∈ E, ‖z γ‖ * Real.exp (γ.card : ℝ)) *
                (Real.exp (∑ γ ∈ TA, ‖z γ‖ * Real.exp (γ.card : ℝ)) * Real.exp (∑ γ ∈ E, ‖z γ‖ * Real.exp (γ.card : ℝ))) := by linarith [hProd]
            _ ≤ ((4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ))) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) :=
                mul_le_mul hSumE hExpComb (by positivity) (by positivity)
            _ = _ := by ring
        have hP2 : ‖polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ -
            polymerZ ℒ.incompat z (A \ TA) / polymerZ ℒ.incompat z A‖ ≤
            2 * (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) *
              Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by
          have hMet := polymerRatio_diff_le_metric ℒ.incompat_refl (fun _ _ => ℒ.incompat_symm) (z := z)
            (a := fun γ => (γ.card : ℝ)) (b := fun γ => 2 * (γ.card : ℝ)) (size := Finset.card)
            (dist := fun γ => ℒ.plaqSetDist γ P_bad) (δ := 1) (by norm_num) hAsubΛ hTAA hDec
            (fun γ hγ => Finset.card_pos.mpr (ℒ.mem_polymers_iff.mp hγ).1) (fun _ _ => by linarith)
            hDistZero (fun γ hγ γ' hγ' hInc => ℒ.plaqSetDist_tri_of_incompat hBad hγ hγ' hInc)
          have hSumW : ∑ γ ∈ TA, ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (ℒ.plaqSetDist γ P_bad : ℝ)) ≤
              (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by
            calc _ ≤ Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * ∑ γ ∈ TA, ‖z γ‖ * Real.exp (3 * (γ.card : ℝ)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
                  have hDR : (d : ℝ) ≤ (C₀.card : ℝ) + (γ.card : ℝ) + (ℒ.plaqSetDist γ P_bad : ℝ) := by
                    exact_mod_cast ℒ.plaqSetDist_le_of_mem_forbidden hBad hC₀ (hTAsubT hγ)
                  have h1 : (1 + (γ.card : ℝ)) * Real.exp (-1 * (ℒ.plaqSetDist γ P_bad : ℝ)) ≤
                      Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) := by
                    have hle : (γ.card : ℝ) + -1 * (ℒ.plaqSetDist γ P_bad : ℝ) ≤ -(d : ℝ) + (C₀.card : ℝ) + 2 * (γ.card : ℝ) := by linarith
                    exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (γ.card : ℝ)]) (Real.exp_nonneg _)).trans_eq
                      (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
                  calc _ = (‖z γ‖ * Real.exp (γ.card : ℝ)) * ((1 + (γ.card : ℝ)) * Real.exp (-1 * (ℒ.plaqSetDist γ P_bad : ℝ))) := by ring
                    _ ≤ (‖z γ‖ * Real.exp (γ.card : ℝ)) * (Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * Real.exp (2 * (γ.card : ℝ))) :=
                        mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
                    _ = Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := by
                        rw [show Real.exp (3 * (γ.card : ℝ)) = Real.exp (γ.card : ℝ) * Real.exp (2 * (γ.card : ℝ)) by rw [← Real.exp_add]; congr 1; ring]; ring
              _ ≤ Real.exp (-(d : ℝ) + (C₀.card : ℝ)) * ∑ γ ∈ T, ‖z γ‖ * Real.exp (3 * (γ.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTAsubT fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
              _ ≤ (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ) + (C₀.card : ℝ))]
          have hExpTA : Real.exp (∑ γ ∈ TA, ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) :=
            Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg hTAsubT fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum1)
          calc _ ≤ 2 * ((4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ))) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) :=
                hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpTA (Real.exp_nonneg _) (by positivity))
            _ = _ := by ring
        have hTri := norm_add_le (polymerZ ℒ.incompat z (Λ \ T) / polymerZ ℒ.incompat z Λ - polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ)
          (polymerZ ℒ.incompat z (Λ \ TA) / polymerZ ℒ.incompat z Λ - polymerZ ℒ.incompat z (A \ TA) / polymerZ ℒ.incompat z A)
        rw [sub_add_sub_cancel] at hTri; change ‖polymerZ ℒ.incompat z (Λ \ T) / polymerZ ℒ.incompat z Λ -
          polymerZ ℒ.incompat z (A \ TA) / polymerZ ℒ.incompat z A‖ ≤ _; linarith
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
        glExpect_eq_sum_bdryClusters ℒ μ₀ η₁ hCont₁ hDep₁ B f hfCont hfDep,
        glExpect_eq_sum_bdryClusters ℒ μ₀ η₂ hCont₂ hDep₂ B f hfCont hfDep, ← Finset.sum_sub_distrib]
      have hTermBound : ∀ C₀ ∈ ℒ.bdryClusters B,
          ‖(glClusterInt ℒ μ₀ η₁ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₁ B C₀ - (glClusterInt ℒ μ₀ η₂ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₂ B C₀‖ ≤
            (2 + 24 * (P.card : ℝ)) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) *
              (ε ^ C₀.card * Real.exp (3 * (C₀.card : ℝ))) := fun C₀ hC₀ => by
        by_cases hSmallC : C₀.card < d
        · have hIntEq : glClusterInt ℒ μ₀ η₁ f C₀ = glClusterInt ℒ μ₀ η₂ f C₀ := by
            unfold glClusterInt
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => ?_))
            refine hAgree q (fun hqBad => ?_) U
            obtain ⟨p, hpP, hqp⟩ := ℒ.exists_mem_dist_le_card_of_bdryCluster hC₀ hq
            have hdp := ℒ.plaqSetDist_le_of_mem hpP hqBad
            rw [ℒ.dist_symm] at hqp; omega
          rw [hIntEq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hRatEq : polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) /
              polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) A =
              polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) /
              polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) A := by
            rw [hPolyEqA _ Finset.sdiff_subset, hPolyEqA A Finset.Subset.rfl]
          have hS1 := hPolyStep η₁ hDec₁ hC₀; have hS2 := hPolyStep η₂ hDec₂ hC₀
          dsimp only at hS1 hS2
          have hDiffR : ‖glPolyRatio ℒ μ₀ η₁ B C₀ - glPolyRatio ℒ μ₀ η₂ B C₀‖ ≤
              6 * (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) := by
            calc ‖glPolyRatio ℒ μ₀ η₁ B C₀ - glPolyRatio ℒ μ₀ η₂ B C₀‖
                = ‖(glPolyRatio ℒ μ₀ η₁ B C₀ - polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) / polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) A) -
                    (glPolyRatio ℒ μ₀ η₂ B C₀ - polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) / polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) A)‖ := by
                  rw [hRatEq, sub_sub_sub_cancel_right]
              _ ≤ ‖glPolyRatio ℒ μ₀ η₁ B C₀ - polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) / polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₁) A‖ +
                  ‖glPolyRatio ℒ μ₀ η₂ B C₀ - polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) (A \ (ℒ.forbiddenPolymers B C₀ ∩ A)) / polymerZ ℒ.incompat (glActivityC ℒ μ₀ η₂) A‖ := norm_sub_le _ _
              _ ≤ _ := by linarith [hS1, hS2]
          have hP1 : (1 : ℝ) ≤ 4 * (P.card : ℝ) := by
            have hPc : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
            linarith
          have hLinExp : 4 * (P.card : ℝ) + (C₀.card : ℝ) ≤ 4 * (P.card : ℝ) * Real.exp (C₀.card : ℝ) := by
            nlinarith [Real.add_one_le_exp (C₀.card : ℝ), Nat.cast_nonneg (α := ℝ) C₀.card]
          have hDiffR2 : ‖glPolyRatio ℒ μ₀ η₁ B C₀ - glPolyRatio ℒ μ₀ η₂ B C₀‖ ≤
              24 * (P.card : ℝ) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * Real.exp (3 * (C₀.card : ℝ)) := by
            refine hDiffR.trans ?_
            have hE : Real.exp (C₀.card : ℝ) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) =
                Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * Real.exp (3 * (C₀.card : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc 6 * (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ))
                ≤ 6 * (4 * (P.card : ℝ) * Real.exp (C₀.card : ℝ)) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinExp (by norm_num)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
              _ = 24 * (P.card : ℝ) * (Real.exp (C₀.card : ℝ) * Real.exp (4 * (P.card : ℝ) + (C₀.card : ℝ)) * Real.exp (-(d : ℝ) + (C₀.card : ℝ))) := by ring
              _ = _ := by rw [hE]; ring
          have hI := abs_glClusterInt_le ℒ μ₀ η₂ hCont₂ hB₂ hfCont hf1 C₀
          calc _ ≤ ε ^ C₀.card * (24 * (P.card : ℝ) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * Real.exp (3 * (C₀.card : ℝ))) :=
                mul_le_mul hI hDiffR2 (norm_nonneg _) (pow_nonneg hε0 _)
            _ ≤ _ := by
                have hnn : 0 ≤ Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * (ε ^ C₀.card * Real.exp (3 * (C₀.card : ℝ))) := by positivity
                linarith
        · have hdLe : (d : ℝ) ≤ (C₀.card : ℝ) := by exact_mod_cast le_of_not_gt hSmallC
          have hEachR : ∀ (η : ℒ.Plaq → GLCfg ℒ G → ℝ)
              (hDec : KoteckyPreissDecayCond ℒ.incompat (glActivityC ℒ μ₀ η) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) Λ),
              ‖glPolyRatio ℒ μ₀ η B C₀‖ ≤ Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * Real.exp (3 * (C₀.card : ℝ)) := fun η hDec => by
            have hSub : ℒ.forbiddenPolymers B C₀ ⊆ Λ := fun γ hγ => (ℒ.mem_forbiddenPolymers_iff.mp hγ).1
            have h1 := (polymerZ_sdiff_ratio_le ℒ.incompat_refl (fun _ _ => ℒ.incompat_symm) hDec.toKoteckyPreissCond hSub).trans
              (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans
                ((sum_forbidden_exp3_le_gl ℒ μ₀ η B C₀ hDec).trans
                  (show (B.card : ℝ) + (C₀.card : ℝ) ≤ 4 * (P.card : ℝ) + (C₀.card : ℝ) by linarith))))
            unfold glPolyRatio
            refine h1.trans ?_; rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₀.card])
          have h1 := mul_le_mul (abs_glClusterInt_le ℒ μ₀ η₁ hCont₁ hB₁ hfCont hf1 C₀) (hEachR η₁ hDec₁) (norm_nonneg _) (pow_nonneg hε0 _)
          have h2 := mul_le_mul (abs_glClusterInt_le ℒ μ₀ η₂ hCont₂ hB₂ hfCont hf1 C₀) (hEachR η₂ hDec₂) (norm_nonneg _) (pow_nonneg hε0 _)
          have hTri := norm_sub_le ((glClusterInt ℒ μ₀ η₁ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₁ B C₀) ((glClusterInt ℒ μ₀ η₂ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₂ B C₀)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hTri
          have hnn : 0 ≤ (P.card : ℝ) * (Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * (ε ^ C₀.card * Real.exp (3 * (C₀.card : ℝ)))) := by positivity
          linarith
      calc _ ≤ ∑ C₀ ∈ ℒ.bdryClusters B, ‖(glClusterInt ℒ μ₀ η₁ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₁ B C₀ -
              (glClusterInt ℒ μ₀ η₂ f C₀ : ℂ) * glPolyRatio ℒ μ₀ η₂ B C₀‖ := norm_sum_le _ _
        _ ≤ ∑ C₀ ∈ ℒ.bdryClusters B, (2 + 24 * (P.card : ℝ)) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) *
              (ε ^ C₀.card * Real.exp (3 * (C₀.card : ℝ))) := Finset.sum_le_sum hTermBound
        _ = (2 + 24 * (P.card : ℝ)) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) *
              ∑ C₀ ∈ ℒ.bdryClusters B, ε ^ C₀.card * Real.exp (3 * (C₀.card : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 + 24 * (P.card : ℝ)) * Real.exp (4 * (P.card : ℝ)) * Real.exp (-(d : ℝ)) * (2 * (2 : ℝ) ^ (24 * P.card)) :=
            mul_le_mul_of_nonneg_left (sum_bdryClusters_exp3_le_gl ℒ P hε0 hSmall) (by positivity)
        _ = bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := by unfold bcDiffPrefactor; ring
    · -- `P = ∅`: `f` is constant, so both expectations equal that constant.
      have hPE : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      obtain ⟨g₀⟩ : Nonempty G := by
        by_contra h; rw [not_nonempty_iff] at h
        have h1 : μ₀ Set.univ = 1 := measure_univ; rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
      let c : ℝ := f (fun _ => g₀)
      have hfConst : ∀ U, f U = c := fun U => hfDep U (fun _ => g₀) fun e he => by simp [PlaqLattice.plaqSetEdges, hPE] at he
      have hE1 : glExpect ℒ μ₀ η₁ f = c := by
        unfold glExpect; simp_rw [hfConst]; rw [integral_const_mul]
        exact mul_div_cancel_right₀ _ (glZ_pos ℒ μ₀ η₁ hCont₁ hεLt1 hB₁).ne'
      have hE2 : glExpect ℒ μ₀ η₂ f = c := by
        unfold glExpect; simp_rw [hfConst]; rw [integral_const_mul]
        exact mul_div_cancel_right₀ _ (glZ_pos ℒ μ₀ η₂ hCont₂ hεLt1 hB₂).ne'
      rw [hE1, hE2, sub_self, abs_zero]; exact mul_nonneg (bcDiffPrefactor_nonneg _) (Real.exp_nonneg _)
  · -- `P_bad = ∅`: `η₁ = η₂` identically.
    have hBadE : P_bad = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBad
    have hEq : η₁ = η₂ := funext fun p => funext fun U => hAgree p (by simp [hBadE]) U
    rw [hEq, sub_self, abs_zero]; exact mul_nonneg (bcDiffPrefactor_nonneg _) (Real.exp_nonneg _)

/-- Rescaled version of `glExpect_diff_le_of_agree_outside` for any bounded observable `|f U| ≤ M`. -/
theorem glExpect_diff_le_of_agree_outside_bounded {η₁ η₂ : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hCont₁ : ∀ p, Continuous (η₁ p)) (hCont₂ : ∀ p, Continuous (η₂ p))
    (hDep₁ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₁ p U = η₁ p V)
    (hDep₂ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₂ p U = η₂ p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB₁ : ∀ p U, |η₁ p U| ≤ ε) (hB₂ : ∀ p U, |η₂ p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {P P_bad : Finset ℒ.Plaq} (hAgree : ∀ p, p ∉ P_bad → ∀ U, η₁ p U = η₂ p U)
    {f : GLCfg ℒ G → ℝ} (hfCont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ U, |f U| ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ ℒ.plaqSetEdges P, U e = V e) → f U = f V) :
    |glExpect ℒ μ₀ η₁ f - glExpect ℒ μ₀ η₂ f| ≤
      M * bcDiffPrefactor P.card * Real.exp (-(ℒ.plaqSetDist P P_bad : ℝ)) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hf0 : f = 0 := funext fun U => abs_nonpos_iff.mp (hfM U)
    have hE0 : ∀ η, glExpect ℒ μ₀ η 0 = 0 := fun η => by simp [glExpect]
    rw [hf0, hE0, hE0, sub_self, abs_zero]; simp
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hScale : ∀ η, glExpect ℒ μ₀ η (fun U => M⁻¹ * f U) = M⁻¹ * glExpect ℒ μ₀ η f := fun η => by
      unfold glExpect; simp_rw [mul_assoc]; rw [integral_const_mul, mul_div_assoc]
    have hB := glExpect_diff_le_of_agree_outside ℒ μ₀ hCont₁ hCont₂ hDep₁ hDep₂ hε0 hB₁ hB₂ hSmall hAgree
      (f := fun U => M⁻¹ * f U) (continuous_const.mul hfCont)
      (fun U => by rw [abs_mul, abs_inv, abs_of_pos hMpos]; exact (inv_mul_le_iff₀ hMpos).mpr (by simpa using hfM U))
      (fun U V hUV => by rw [hfDep U V hUV])
    rw [hScale, hScale, ← mul_sub, abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_le_iff₀ hMpos] at hB
    linarith

/-- Complex-valued Boltzmann expectation on `(ℒ, G, μ₀)` with plaquette perturbation `η`. -/
def glExpectC (η : ℒ.Plaq → GLCfg ℒ G → ℝ) (f : GLCfg ℒ G → ℂ) : ℂ :=
  (glExpect ℒ μ₀ η (fun U => (f U).re) : ℂ) + Complex.I * (glExpect ℒ μ₀ η (fun U => (f U).im) : ℂ)

/-- Complex-valued uniform exponential boundary-sensitivity bound for any bounded continuous
local observable `f : (ℒ.Link → G) → ℂ` with `‖f U‖ ≤ M`. -/
theorem glExpectC_diff_le_of_agree_outside_bounded {η₁ η₂ : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hCont₁ : ∀ p, Continuous (η₁ p)) (hCont₂ : ∀ p, Continuous (η₂ p))
    (hDep₁ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₁ p U = η₁ p V)
    (hDep₂ : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η₂ p U = η₂ p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB₁ : ∀ p U, |η₁ p U| ≤ ε) (hB₂ : ∀ p U, |η₂ p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {P P_bad : Finset ℒ.Plaq} (hAgree : ∀ p, p ∉ P_bad → ∀ U, η₁ p U = η₂ p U)
    {f : GLCfg ℒ G → ℂ} (hfCont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ U, ‖f U‖ ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ ℒ.plaqSetEdges P, U e = V e) → f U = f V) :
    ‖glExpectC ℒ μ₀ η₁ f - glExpectC ℒ μ₀ η₂ f‖ ≤
      2 * M * bcDiffPrefactor P.card * Real.exp (-(ℒ.plaqSetDist P P_bad : ℝ)) := by
  have hRe := glExpect_diff_le_of_agree_outside_bounded ℒ μ₀ hCont₁ hCont₂ hDep₁ hDep₂ hε0 hB₁ hB₂ hSmall hAgree
    (Complex.continuous_re.comp hfCont) hM (fun U => (Complex.abs_re_le_norm (f U)).trans (hfM U))
    (fun U V hUV => congrArg Complex.re (hfDep U V hUV))
  have hIm := glExpect_diff_le_of_agree_outside_bounded ℒ μ₀ hCont₁ hCont₂ hDep₁ hDep₂ hε0 hB₁ hB₂ hSmall hAgree
    (Complex.continuous_im.comp hfCont) hM (fun U => (Complex.abs_im_le_norm (f U)).trans (hfM U))
    (fun U V hUV => congrArg Complex.im (hfDep U V hUV))
  have hEq : glExpectC ℒ μ₀ η₁ f - glExpectC ℒ μ₀ η₂ f =
      ((glExpect ℒ μ₀ η₁ (fun U => (f U).re) - glExpect ℒ μ₀ η₂ (fun U => (f U).re) : ℝ) : ℂ) +
      Complex.I * ((glExpect ℒ μ₀ η₁ (fun U => (f U).im) - glExpect ℒ μ₀ η₂ (fun U => (f U).im) : ℝ) : ℂ) := by
    unfold glExpectC; push_cast; ring
  rw [hEq]
  calc ‖((glExpect ℒ μ₀ η₁ (fun U => (f U).re) - glExpect ℒ μ₀ η₂ (fun U => (f U).re) : ℝ) : ℂ) +
        Complex.I * ((glExpect ℒ μ₀ η₁ (fun U => (f U).im) - glExpect ℒ μ₀ η₂ (fun U => (f U).im) : ℝ) : ℂ)‖
      ≤ ‖((glExpect ℒ μ₀ η₁ (fun U => (f U).re) - glExpect ℒ μ₀ η₂ (fun U => (f U).re) : ℝ) : ℂ)‖ +
        ‖Complex.I * ((glExpect ℒ μ₀ η₁ (fun U => (f U).im) - glExpect ℒ μ₀ η₂ (fun U => (f U).im) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |glExpect ℒ μ₀ η₁ (fun U => (f U).re) - glExpect ℒ μ₀ η₂ (fun U => (f U).re)| +
        |glExpect ℒ μ₀ η₁ (fun U => (f U).im) - glExpect ℒ μ₀ η₂ (fun U => (f U).im)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ M * bcDiffPrefactor P.card * Real.exp (-(ℒ.plaqSetDist P P_bad : ℝ)) +
        M * bcDiffPrefactor P.card * Real.exp (-(ℒ.plaqSetDist P P_bad : ℝ)) := add_le_add hRe hIm
    _ = _ := by ring

end DiffTheorem

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
