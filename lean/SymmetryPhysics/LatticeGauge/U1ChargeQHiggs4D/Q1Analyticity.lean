/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1BoxPolymer

/-!
# Charge-1 Joint Real Analyticity & Infinite-Volume Free-Energy Limit

Proves joint complex and real analyticity of the infinite-volume per-site free-energy density for
the 4D compact `U(1)` charge-1 Villain–Higgs lattice model across the open connected domain
`OpenRegionU1FS ⊃ RegionU1FS`:

1. **Joint Complex Analyticity (`analyticOnNhd_u1Q1FreeEnergyDensityC`):**
   `polyFreeEnergyU1Q1C` and `u1Q1FreeEnergyDensityC` satisfy `AnalyticOnNhd ℂ` throughout
   `OmegaU1FS = OmegaSmallBetaU1 ∪ OmegaHiggsWedgeU1`.
2. **Real-Slice Agreement & Joint Real Analyticity (`u1Q1FreeEnergyDensity_eq_re`,
   `analyticOnNhd_u1Q1FreeEnergyDensity`):**
   On `OpenRegionU1FS`, `u1Q1FreeEnergyDensity` agrees with the real part of
   `u1Q1FreeEnergyDensityC` and satisfies `AnalyticOnNhd ℝ` and `ContDiffOn ℝ ⊤`.
3. **Thermodynamic Limit (`tendsto_u1Q1FreeEnergyDensity`):**
   For every `(β, κ) ∈ OpenRegionU1FS` and every growing box sequence `LSeq`,
   `Real.log (u1ChargeQFullZ (Lplus1 (LSeq k)) 1 β κ) / (∏ ρ, LSeq k ρ) → u1Q1FreeEnergyDensity (β, κ)`.

## Scope
This theorem establishes joint real analyticity on the open connected region `OpenRegionU1FS`
(which bridges small `β` for all `κ ∈ ℝ` to arbitrarily large `β > 0` in the Higgs wedge
`κ ≥ 2 ^ 58 * (β ^ 2 + 1)`, avoiding the large-`β`, small-`κ` Coulomb phase). It does not claim
that the 4D `U(1)` charge-1 Higgs model has a single phase across all `(β, κ) ∈ [0, ∞)²`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.U1D4Strong

noncomputable section

/-! ### 1. Polymorphic Complex Polymer Increment Engine -/

private lemma exp_quarter_sub_one_le_half' : Real.exp (1 / 4) - 1 ≤ 1 / 2 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hLe : Real.exp (1 / 4) ≤ 3 / 2 := by
    by_contra hGt; push Not at hGt
    have : (3 / 2 : ℝ) ^ 4 < (Real.exp (1 / 4)) ^ 4 := pow_lt_pow_left₀ hGt (by norm_num) (by norm_num)
    rw [h4] at this; norm_num at this; linarith
  linarith

private lemma differentiableAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun ζ => ∏ i ∈ s, f i ζ) z := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a t ha ih =>
    have hEq : (fun ζ => ∏ i ∈ insert a t, f i ζ) = fun ζ => f a ζ * ∏ i ∈ t, f i ζ :=
      funext fun _ => Finset.prod_insert ha
    rw [hEq]; exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma plaqC_ratio_in_half_ball' (S : PlaqPolymerSystem4D) (zC : S.P → ℂ) (d : ℕ)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat zC S.a S.b (S.polymersIn U))
    (hOrig : ∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) ≤ 1 / 4) :
    let Λ := S.boxPolymers (centeredBox d).lo (centeredBox d).L
    let B := lexLe S.anchor Λ 0; let T := lexEq S.anchor Λ 0
    ‖polymerZ S.incompat zC (B \ T) / polymerZ S.incompat zC B - 1‖ ≤ 1 / 2 := by
  intro Λ B T
  have hDecB := (hKP (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)
  have hSub : T ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have h1 := polymerZ_sdiff_ratio_sub_one_le S.incompat_refl S.incompat_symm hDecB.toKoteckyPreissCond hSub
  have hSumLe : ∑ γ ∈ T, ‖zC γ‖ * Real.exp (S.a γ) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold PlaqPolymerSystem4D.b; linarith [Nat.cast_nonneg (α := ℝ) (S.plaqs γ).card]))
      (norm_nonneg _)).trans (hOrig _)
  exact h1.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hSumLe) 1).trans exp_quarter_sub_one_le_half')

private lemma norm_centeredIncPlaqC_sub_le' (S : PlaqPolymerSystem4D) (zC : S.P → ℂ)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat zC S.a S.b (S.polymersIn U))
    (hOrig : ∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) ≤ 1 / 4)
    {d m : ℕ} (hdm : d ≤ m) :
    ‖centeredIncPlaqC S zC m - centeredIncPlaqC S zC d‖ ≤ 3 * Real.exp (-(d : ℝ)) := by
  set Bbox := S.boxPolymers (centeredBox m).lo (centeredBox m).L
  set Abox := S.boxPolymers (centeredBox d).lo (centeredBox d).L
  set B := lexLe S.anchor Bbox 0; set A := lexLe S.anchor Abox 0
  set TB := lexEq S.anchor Bbox 0; set TA := lexEq S.anchor Abox 0; set E := TB \ A
  have hBoxLe : BoxLe (centeredBox d).lo (centeredBox d).L (centeredBox m).lo (centeredBox m).L :=
    fun _ => by simp [centeredBox]; omega
  have hABbox : Abox ⊆ Bbox := S.boxPolymers_mono hBoxLe
  have hAB : A ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have hTBsubB : TB ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have hTATB : TA ⊆ TB := fun γ hγ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, A, lexEq, lexLe, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, h0⟩ => ⟨hABbox hA, h0⟩) (fun h => h.1),
      fun ⟨hB, h0⟩ => by by_cases hA : γ ∈ Abox; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hB, h0⟩, fun h => hA h.1⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hγ).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hDecB : KoteckyPreissDecayCond S.incompat zC S.a S.b B :=
    (hKP (shiftedBoxPlaqs (centeredBox m).lo (centeredBox m).L)).mono (A := B) (Finset.filter_subset _ _)
  have hKPB := hDecB.toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) ≤ 1 / 4 := hOrig _
  have hSumTBx : ∑ γ ∈ TB, ‖zC γ‖ * Real.exp (S.a γ) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold PlaqPolymerSystem4D.b; linarith [Nat.cast_nonneg (α := ℝ) (S.plaqs γ).card]))
      (norm_nonneg _)).trans hSumTB
  have hSumTAx : ∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ) ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSumTBx
  have hNotAbox : ∀ γ ∈ B \ A, γ ∉ Abox := fun γ hγ hAbox =>
    (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hAbox, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2⟩)
  have hPiece1 : ‖polymerZ S.incompat zC (B \ TB) / polymerZ S.incompat zC B -
      polymerZ S.incompat zC (B \ TA) / polymerZ S.incompat zC B‖ ≤
      (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero S.incompat_refl S.incompat_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ S.incompat zC (B \ TB); set zBTA := polymerZ S.incompat zC (B \ TA); set zB := polymerZ S.incompat zC B
    rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
      show zBTB = polymerZ S.incompat zC ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 := polymerZ_sdiff_ratio_le S.incompat_refl S.incompat_symm hKPB (hTAsubA.trans hAB)
    have hR2 := (polymerZ_sdiff_ratio_sub_one_le S.incompat_refl S.incompat_symm
      (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_real _)
    have hSumE : ∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ) ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hZero := S.distToBoxBdry_eq_zero_of_not_mem (hNotAbox γ (Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩))
            have hCardGe : d ≤ (S.plaqs γ).card := by have := S.origin_dist_add_card_ge d (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2; omega
            have hExpLe : Real.exp (S.a γ) ≤ Real.exp (-(d : ℝ)) * Real.exp (S.a γ + S.b γ) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold PlaqPolymerSystem4D.b
              have : (d : ℝ) ≤ ((S.plaqs γ).card : ℝ) := by exact_mod_cast hCardGe
              linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTB : Real.exp (∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ)) *
        Real.exp (∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ)) ≤ Real.exp (1 / 4) := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSumTBx
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ)) *
          (Real.exp (∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ)) * Real.exp (∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ))) := by linarith [hProd]
      _ ≤ ((1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) :=
          mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (by positivity)
      _ = (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by ring
  have hPiece2 : ‖polymerZ S.incompat zC (B \ TA) / polymerZ S.incompat zC B -
      polymerZ S.incompat zC (A \ TA) / polymerZ S.incompat zC A‖ ≤
      2 * (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    have hM := polymerRatio_diff_le_metric S.incompat_refl S.incompat_symm (size := fun γ => (S.plaqs γ).card)
      (dist := S.distToBoxBdry (centeredBox d).lo (centeredBox d).L) (δ := 1) (by norm_num) hAB hTAsubA hDecB
      (fun γ _ => Finset.card_pos.mpr (S.nonempty γ)) (fun γ _ => by unfold PlaqPolymerSystem4D.a PlaqPolymerSystem4D.b; linarith)
      (fun γ hγ => S.distToBoxBdry_eq_zero_of_not_mem (hNotAbox γ hγ)) (fun _ _ _ _ hInc => S.distToBoxBdry_tri _ _ hInc)
    have hSumW : ∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ) * (1 + S.a γ) *
        Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ)) ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hD := S.origin_dist_add_card_ge d (Finset.mem_filter.mp hγ).2
            have h1 : (1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ)) ≤
                Real.exp (-(d : ℝ)) * Real.exp (S.b γ) := by
              have hle : S.a γ + -(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ) ≤ -(d : ℝ) + S.b γ := by
                unfold PlaqPolymerSystem4D.a PlaqPolymerSystem4D.b
                have : (d : ℝ) ≤ (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ) + ((S.plaqs γ).card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (S.a γ)] : 1 + S.a γ ≤ Real.exp (S.a γ))
                (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖zC γ‖ * Real.exp (S.a γ) * ((1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ))) := by ring
              _ ≤ ‖zC γ‖ * Real.exp (S.a γ) * (Real.exp (-(d : ℝ)) * Real.exp (S.b γ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (‖zC γ‖ * Real.exp (S.a γ + S.b γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    calc _ ≤ 2 * ((1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) :=
          hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx) (Real.exp_nonneg _) (by positivity))
      _ = 2 * (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by ring
  set u : ℂ := polymerZ S.incompat zC (B \ TB) / polymerZ S.incompat zC B
  set v : ℂ := polymerZ S.incompat zC (A \ TA) / polymerZ S.incompat zC A
  have hDiffUV : ‖u - v‖ ≤ (3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    set w : ℂ := polymerZ S.incompat zC (B \ TA) / polymerZ S.incompat zC B
    have hTri : ‖u - v‖ ≤ ‖u - w‖ + ‖w - v‖ := by rw [show u - v = (u - w) + (w - v) by ring]; exact norm_add_le _ _
    linarith
  have hLogDiff := norm_complex_log_sub_le (plaqC_ratio_in_half_ball' S zC m hKP hOrig)
    (plaqC_ratio_in_half_ball' S zC d hKP hOrig)
  have hExp32 : Real.exp (1 / 4) ≤ 3 / 2 := by linarith [exp_quarter_sub_one_le_half']
  change ‖-(Complex.log u) - -(Complex.log v)‖ ≤ _
  rw [show -(Complex.log u) - -(Complex.log v) = -(Complex.log u - Complex.log v) by ring, norm_neg]
  calc ‖Complex.log u - Complex.log v‖ ≤ 2 * ‖u - v‖ := hLogDiff
    _ ≤ 2 * ((3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ))) := mul_le_mul_of_nonneg_left hDiffUV (by norm_num)
    _ ≤ 3 * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]

private lemma analyticOnNhd_plaqC' (S : PlaqPolymerSystem4D) (zC : ℂ × ℂ → S.P → ℂ)
    (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω)
    (hKP : ∀ p ∈ Ω, ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat (zC p) S.a S.b (S.polymersIn U))
    (hOrig : ∀ p ∈ Ω, ∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, ‖zC p γ‖ * Real.exp (S.a γ + S.b γ) ≤ 1 / 4)
    (hzCont : ∀ γ : S.P, ContinuousOn (fun p => zC p γ) Ω)
    (hzDiff1 : ∀ γ : S.P, ∀ p ∈ Ω, DifferentiableAt ℂ (fun ζ => zC (ζ, p.2) γ) p.1)
    (hzDiff2 : ∀ γ : S.P, ∀ p ∈ Ω, DifferentiableAt ℂ (fun η => zC (p.1, η) γ) p.2) :
    AnalyticOnNhd ℂ (fun p => limUnder atTop (fun d => centeredIncPlaqC S (zC p) d)) Ω := by
  have hExp0 : Tendsto (fun d : ℕ => 3 * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using h1.const_mul 3
  have hUnif : TendstoUniformlyOn (fun d p => centeredIncPlaqC S (zC p) d)
      (fun p => limUnder atTop (fun d => centeredIncPlaqC S (zC p) d)) atTop Ω := by
    have hLimAll : ∀ p ∈ Ω, ∀ d : ℕ,
        ‖centeredIncPlaqC S (zC p) d - limUnder atTop (fun k => centeredIncPlaqC S (zC p) k)‖ ≤
          3 * Real.exp (-(d : ℝ)) := fun p hp => by
      have hCauchy : CauchySeq (fun d => centeredIncPlaqC S (zC p) d) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := ((tendsto_order.mp hExp0).2 ε hε).exists
        refine ⟨N, fun m hm n hn => ?_⟩; rw [dist_eq_norm]
        rcases le_total n m with hnm | hmn
        · exact lt_of_le_of_lt ((norm_centeredIncPlaqC_sub_le' S (zC p) (hKP p hp) (hOrig p hp) hnm).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
        · rw [norm_sub_rev]
          exact lt_of_le_of_lt ((norm_centeredIncPlaqC_sub_le' S (zC p) (hKP p hp) (hOrig p hp) hmn).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
      rw [hL.limUnder_eq]; intro d; rw [norm_sub_rev]
      exact le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hL)
        (Filter.eventually_atTop.mpr ⟨d, fun m hm => norm_centeredIncPlaqC_sub_le' S (zC p) (hKP p hp) (hOrig p hp) hm⟩)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hExp0.eventually (gt_mem_nhds hε))
    exact Filter.eventually_atTop.mpr ⟨N, fun d hd p hp => by
      rw [dist_eq_norm, norm_sub_rev]; exact (hLimAll p hp d).trans_lt (hN d hd)⟩
  have hPolyZCont : ∀ U : Finset S.P, ContinuousOn (fun p => polymerZ S.incompat (zC p) U) Ω := fun U => by
    unfold polymerZ; exact continuousOn_finsetSum _ fun Γ _ => continuousOn_finsetProd _ fun γ _ => hzCont γ
  have hContInc : ∀ d : ℕ, ContinuousOn (fun p => centeredIncPlaqC S (zC p) d) Ω := fun d p hp => by
    let B := lexLe S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hZne : polymerZ S.incompat (zC p) B ≠ 0 :=
      polymerZ_ne_zero S.incompat_refl S.incompat_symm
        ((hKP p hp (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hRatioCont : ContinuousWithinAt (fun q => polymerZ S.incompat (zC q) (B \ T) / polymerZ S.incompat (zC q) B) Ω p :=
      (hPolyZCont (B \ T) p hp).div (hPolyZCont B p hp) hZne
    have hLogCont : ContinuousAt Complex.log (polymerZ S.incompat (zC p) (B \ T) / polymerZ S.incompat (zC p) B) :=
      (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
        (plaqC_ratio_in_half_ball' S (zC p) d (hKP p hp) (hOrig p hp)))).continuousAt
    exact (ContinuousAt.comp_continuousWithinAt
      (f := fun q => polymerZ S.incompat (zC q) (B \ T) / polymerZ S.incompat (zC q) B) hLogCont hRatioCont).neg
  have hDiff1 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => centeredIncPlaqC S (zC (z, w)) d) (ball a R) := fun d a b R _ hSub w hw z hz => by
    have hzw : (z, w) ∈ Ω := hSub ⟨ball_subset_closedBall hz, hw⟩
    let B := lexLe S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U : Finset S.P, DifferentiableAt ℂ (fun ζ => polymerZ S.incompat (zC (ζ, w)) U) z := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod' _ fun γ _ => hzDiff1 γ (z, w) hzw
    have hZne : polymerZ S.incompat (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero S.incompat_refl S.incompat_symm
        ((hKP (z, w) hzw (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hLogDiff := (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
      (plaqC_ratio_in_half_ball' S (zC (z, w)) d (hKP (z, w) hzw) (hOrig (z, w) hzw)))).differentiableAt
    exact ((hLogDiff.comp z ((hPDiff (B \ T)).div (hPDiff B) hZne)).neg).differentiableWithinAt
  have hDiff2 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => centeredIncPlaqC S (zC (z, w)) d) (ball b R) := fun d a b R _ hSub z hz w hw => by
    have hzw : (z, w) ∈ Ω := hSub ⟨hz, ball_subset_closedBall hw⟩
    let B := lexLe S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U : Finset S.P, DifferentiableAt ℂ (fun η => polymerZ S.incompat (zC (z, η)) U) w := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod' _ fun γ _ => hzDiff2 γ (z, w) hzw
    have hZne : polymerZ S.incompat (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero S.incompat_refl S.incompat_symm
        ((hKP (z, w) hzw (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hLogDiff := (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
      (plaqC_ratio_in_half_ball' S (zC (z, w)) d (hKP (z, w) hzw) (hOrig (z, w) hzw)))).differentiableAt
    exact ((hLogDiff.comp w ((hPDiff (B \ T)).div (hPDiff B) hZne)).neg).differentiableWithinAt
  exact analyticOnNhd_of_tendstoUniformlyOn_polydiscs hΩ (fun a b R _ hSub => hUnif.mono hSub) hContInc hDiff1 hDiff2

/-! ### 2. Complex & Real Charge-1 Free-Energy Density, Joint Analyticity & Limit -/

/-- Complex centered local free-energy increment on `[-d, d]⁴` for the `q = 1` polymer system. -/
def centeredIncU1Q1C (d : ℕ) (p : ℂ × ℂ) : ℂ :=
  centeredIncPlaqC (u1Q1PolymerSystem 0 0) (zU1C p) d

/-- Complex infinite-volume polymer free-energy density on `OmegaU1FS`. -/
def polyFreeEnergyU1Q1C (p : ℂ × ℂ) : ℂ :=
  limUnder atTop (fun d => centeredIncU1Q1C d p)

/-- Complex infinite-volume per-site free-energy density on `OmegaU1FS`. -/
def u1Q1FreeEnergyDensityC (p : ℂ × ℂ) : ℂ :=
  4 * Complex.log (z1HiggsC p.2) + 6 * Complex.log (hatVillainC p.1 0) + polyFreeEnergyU1Q1C p

/-- Real infinite-volume per-site free-energy density for the 4D `U(1)` charge-1 model. -/
def u1Q1FreeEnergyDensity (p : ℝ × ℝ) : ℝ :=
  4 * Real.log (z1HiggsR p.2) + 6 * Real.log (hatVillainR p.1 0) + (u1Q1PolymerSystem p.1 p.2).freeEnergyDensity

private lemma u1Q1_kpDecay_system {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (u1Q1PolymerSystem 0 0).incompat (zU1C p)
      (u1Q1PolymerSystem 0 0).a (u1Q1PolymerSystem 0 0).b ((u1Q1PolymerSystem 0 0).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq (u1Q1PolymerSystem 0 0).anchor ((u1Q1PolymerSystem 0 0).polymersIn U) 0,
        ‖zU1C p γ‖ * Real.exp ((u1Q1PolymerSystem 0 0).a γ + (u1Q1PolymerSystem 0 0).b γ) ≤ 1 / 4) :=
  u1Q1_kpDecay_and_origin hp

/-- Uniform exponential Cauchy bound for `centeredIncU1Q1C d` across all of `OmegaU1FS`. -/
theorem norm_centeredIncU1Q1C_sub_le {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) {d m : ℕ} (hdm : d ≤ m) :
    ‖centeredIncU1Q1C m p - centeredIncU1Q1C d p‖ ≤ 3 * Real.exp (-(d : ℝ)) := by
  have ⟨hKP, hOrig⟩ := u1Q1_kpDecay_system hp
  exact norm_centeredIncPlaqC_sub_le' (u1Q1PolymerSystem 0 0) (zU1C p) hKP hOrig hdm

/-- **Joint Complex Analyticity on `OmegaU1FS`:** Both `polyFreeEnergyU1Q1C` and
`u1Q1FreeEnergyDensityC` satisfy `AnalyticOnNhd ℂ` throughout `OmegaU1FS`. -/
theorem analyticOnNhd_u1Q1FreeEnergyDensityC :
    AnalyticOnNhd ℂ polyFreeEnergyU1Q1C OmegaU1FS ∧
    AnalyticOnNhd ℂ u1Q1FreeEnergyDensityC OmegaU1FS := by
  have hPolyAn : AnalyticOnNhd ℂ polyFreeEnergyU1Q1C OmegaU1FS :=
    analyticOnNhd_plaqC' (u1Q1PolymerSystem 0 0) zU1C OmegaU1FS isOpen_omegaU1FS
      (fun _ hp => (u1Q1_kpDecay_system hp).1) (fun _ hp => (u1Q1_kpDecay_system hp).2)
      continuousOn_zU1C (fun γ _ hp => differentiableAt_zU1C_fst γ hp) (fun γ _ hp => differentiableAt_zU1C_snd γ hp)
  have hLogAn : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd (fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hZ1An : AnalyticOnNhd ℂ z1HiggsC Set.univ :=
    differentiable_z1HiggsC.differentiableOn.analyticOnNhd isOpen_univ
  have hHat0An : AnalyticOnNhd ℂ (fun β : ℂ => hatVillainC β 0) {β : ℂ | 0 < β.re} :=
    (differentiableOn_hatVillainC 0).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hLogZ1 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Complex.log (z1HiggsC p.2)) OmegaU1FS := fun p hp =>
    AnalyticAt.comp (g := Complex.log) (f := fun q : ℂ × ℂ => z1HiggsC q.2)
      (hLogAn (z1HiggsC p.2) (z1HiggsC_slitPlane_and_ratio (mem_omegaU1FS_hatVillain_re_gt_half hp).2.2).2.1)
      (AnalyticAt.comp (g := z1HiggsC) (f := Prod.snd) (hZ1An p.2 (Set.mem_univ _)) (analyticAt_snd (𝕜 := ℂ)))
  have hLogHat : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Complex.log (hatVillainC p.1 0)) OmegaU1FS := fun p hp => by
    have hRe := mem_omegaU1FS_hatVillain_re_gt_half hp
    have hSlit : hatVillainC p.1 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hRe.2.1]))
    exact AnalyticAt.comp (g := Complex.log) (f := fun q : ℂ × ℂ => hatVillainC q.1 0)
      (hLogAn (hatVillainC p.1 0) hSlit)
      (AnalyticAt.comp (g := fun β => hatVillainC β 0) (f := Prod.fst) (hHat0An p.1 hRe.1) (analyticAt_fst (𝕜 := ℂ)))
  exact ⟨hPolyAn, ((analyticOnNhd_const.mul hLogZ1).add (analyticOnNhd_const.mul hLogHat)).add hPolyAn⟩

/-- Real-slice Kotecký–Preiss decay and origin bound on `OpenRegionU1FS`. -/
lemma u1Q1PolymerSystem_kp_real {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionU1FS) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (u1Q1PolymerSystem β κ).incompat
      (u1Q1PolymerSystem β κ).zC (u1Q1PolymerSystem β κ).a (u1Q1PolymerSystem β κ).b
      ((u1Q1PolymerSystem β κ).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq (u1Q1PolymerSystem β κ).anchor ((u1Q1PolymerSystem β κ).polymersIn U) 0,
      |(u1Q1PolymerSystem β κ).zR γ| * Real.exp ((u1Q1PolymerSystem β κ).a γ + (u1Q1PolymerSystem β κ).b γ) ≤ 1 / 4) := by
  have hβPos : 0 < β := by simpa using (mem_omegaU1FS_hatVillain_re_gt_half hp).1
  obtain ⟨hKP, hOrig⟩ := u1Q1_kpDecay_and_origin hp
  refine ⟨fun U => ?_, fun U => ?_⟩
  · change KoteckyPreissDecayCond incompatPlaq (fun γ : PlaqClusterZ4 => (zU1R β κ γ : ℂ)) aPlaq bPlaq (clustersIn U)
    rw [show (fun γ : PlaqClusterZ4 => (zU1R β κ γ : ℂ)) = zU1C ((β : ℂ), (κ : ℂ)) from funext (zU1R_ofReal hβPos κ)]
    exact hKP U
  · change ∑ γ ∈ lexEq anchorPlaq (clustersIn U) 0, |zU1R β κ γ| * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 4
    have hEqN : ∀ γ : PlaqClusterZ4, |zU1R β κ γ| = ‖zU1C ((β : ℂ), (κ : ℂ)) γ‖ := fun γ => by
      rw [← zU1R_ofReal hβPos κ, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hEqN]; exact hOrig U

lemma u1Q1FreeEnergyDensity_eq_re {p : ℝ × ℝ} (hp : p ∈ OpenRegionU1FS) :
    u1Q1FreeEnergyDensity p = (u1Q1FreeEnergyDensityC ((p.1 : ℂ), (p.2 : ℂ))).re := by
  have hβPos : 0 < p.1 := by simpa using (mem_omegaU1FS_hatVillain_re_gt_half hp).1
  obtain ⟨hKPr, hOrigR⟩ := u1Q1PolymerSystem_kp_real hp
  have hIncEq : ∀ d : ℕ, centeredIncU1Q1C d ((p.1 : ℂ), (p.2 : ℂ)) =
      (((u1Q1PolymerSystem p.1 p.2).centeredIncrement d : ℝ) : ℂ) := fun d => by
    let S := u1Q1PolymerSystem p.1 p.2
    let Λ := S.boxPolymers (centeredBox d).lo (centeredBox d).L
    let B := lexLe S.anchor Λ 0; let T := lexEq S.anchor Λ 0
    have hZ : ∀ U : Finset S.P,
        polymerZ S.incompat S.zC U = ((polymerZR S.incompat S.zR U : ℝ) : ℂ) := fun U =>
      (polymerZR_ofReal S.zR U).symm
    have hEqC : zU1C ((p.1 : ℂ), (p.2 : ℂ)) = (S.zC : PlaqClusterZ4 → ℂ) :=
      funext fun γ => (zU1R_ofReal hβPos p.2 γ).symm
    change -(Complex.log (polymerZ S.incompat (zU1C ((p.1 : ℂ), (p.2 : ℂ))) (B \ T) /
      polymerZ S.incompat (zU1C ((p.1 : ℂ), (p.2 : ℂ))) B)) =
      ((-(Real.log (polymerZR S.incompat S.zR (B \ T) / polymerZR S.incompat S.zR B)) : ℝ) : ℂ)
    rw [show (zU1C ((p.1 : ℂ), (p.2 : ℂ)) : S.P → ℂ) = S.zC from hEqC, hZ (B \ T), hZ B, ← Complex.ofReal_div]
    have hKPd : KoteckyPreissCond S.incompat S.zC S.a B :=
      ((hKPr (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hPos1 : 0 < polymerZR S.incompat S.zR (B \ T) :=
      (polymerZR_pos_and_erase_bounds S.incompat_refl S.incompat_symm hKPd (B \ T) Finset.sdiff_subset).1
    have hPos2 : 0 < polymerZR S.incompat S.zR B :=
      (polymerZR_pos_and_erase_bounds S.incompat_refl S.incompat_symm hKPd B Finset.Subset.rfl).1
    rw [← Complex.ofReal_log (div_pos hPos1 hPos2).le, Complex.ofReal_neg]
  have hLimReal := ((u1Q1PolymerSystem p.1 p.2).tendsto_centeredIncrement (by norm_num) hKPr hOrigR).1
  have hLimC : Tendsto (fun d => centeredIncU1Q1C d ((p.1 : ℂ), (p.2 : ℂ))) atTop
      (𝓝 (((u1Q1PolymerSystem p.1 p.2).freeEnergyDensity : ℝ) : ℂ)) := by
    simp_rw [hIncEq]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hLimReal
  have hPolyEq : polyFreeEnergyU1Q1C ((p.1 : ℂ), (p.2 : ℂ)) = (((u1Q1PolymerSystem p.1 p.2).freeEnergyDensity : ℝ) : ℂ) :=
    hLimC.limUnder_eq
  unfold u1Q1FreeEnergyDensity u1Q1FreeEnergyDensityC
  rw [hPolyEq, z1HiggsC_ofReal, hatVillainC_ofReal hβPos, ← Complex.ofReal_log (z1HiggsR_pos p.2).le,
    ← Complex.ofReal_log (hatVillainR_pos 0).le]
  simp

/-- **Joint Real Analyticity Across `OpenRegionU1FS`:**
`u1Q1FreeEnergyDensity` is jointly real-analytic (`AnalyticOnNhd ℝ` and `ContDiffOn ℝ ⊤`) on the
connected open domain `OpenRegionU1FS`. -/
theorem analyticOnNhd_u1Q1FreeEnergyDensity :
    AnalyticOnNhd ℝ u1Q1FreeEnergyDensity OpenRegionU1FS ∧
    ContDiffOn ℝ ⊤ u1Q1FreeEnergyDensity OpenRegionU1FS := by
  have h := analyticOnNhd_real_of_complex analyticOnNhd_u1Q1FreeEnergyDensityC.2 isOpen_openRegionU1FS
    (fun _ h => h) (fun _ h => u1Q1FreeEnergyDensity_eq_re h)
  exact ⟨h.1, h.2.2⟩

/-- **Infinite-Volume Thermodynamic Limit Across `OpenRegionU1FS`:**
For EVERY `(β, κ) ∈ OpenRegionU1FS` and EVERY growing 4D box sequence `LSeq`, the per-site full
gauge–Higgs free-energy density converges to `u1Q1FreeEnergyDensity (β, κ)`. -/
theorem tendsto_u1Q1FreeEnergyDensity {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionU1FS)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (u1ChargeQFullZ (Lplus1 (LSeq k)) 1 β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (u1Q1FreeEnergyDensity (β, κ))) := by
  obtain ⟨hKPr, hOrigR⟩ := u1Q1PolymerSystem_kp_real hp
  have hPoly := (u1Q1PolymerSystem β κ).tendsto_log_polymerZR_div_volume (by norm_num) hKPr hOrigR LSeq hGrow
  have hLinkR := tendsto_card_link4D_div_volume LSeq hGrow
  have hPlaqR := tendsto_card_plaq4D_div_volume LSeq hGrow
  refine (((hLinkR.mul_const (Real.log (z1HiggsR κ))).add (hPlaqR.mul_const (Real.log (hatVillainR β 0)))).add hPoly).congr fun k => ?_
  have hPpos : 0 < polymerZR (u1Q1PolymerSystem β κ).incompat (u1Q1PolymerSystem β κ).zR
      ((u1Q1PolymerSystem β κ).boxPolymers 0 (LSeq k)) :=
    (polymerZR_pos_and_erase_bounds (u1Q1PolymerSystem β κ).incompat_refl
      (u1Q1PolymerSystem β κ).incompat_symm (hKPr (shiftedBoxPlaqs 0 (LSeq k))).toKoteckyPreissCond _ Finset.Subset.rfl).1
  rw [u1ChargeQFullZ_eq_unitaryZ, u1Charge1UnitaryZ_eq_polymerZR,
    Real.log_mul (mul_pos (pow_pos (z1HiggsR_pos κ) _) (pow_pos (hatVillainR_pos 0) _)).ne' hPpos.ne',
    Real.log_mul (pow_pos (z1HiggsR_pos κ) _).ne' (pow_pos (hatVillainR_pos 0) _).ne',
    Real.log_pow, Real.log_pow, add_div, add_div, mul_div_right_comm, mul_div_right_comm]

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
