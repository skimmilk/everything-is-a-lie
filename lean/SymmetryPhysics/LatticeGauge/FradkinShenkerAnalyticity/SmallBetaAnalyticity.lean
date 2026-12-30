/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaPolymer

/-!
# Small-`β` Infinite-Volume Free-Energy Density, BC Independence & Joint Analyticity

Builds on `SmallBetaPolymer.lean` to prove across the entire small-`β` strip `StripSmallBeta`
(ALL `κ ≥ 0`) and its open complex neighborhood `OmegaSmallBeta ⊂ ℂ × ℂ`:

1. **Uniform Exponential Convergence of Complex Centered Increments (`norm_centeredIncSmallBetaC_sub_le`):**
   `‖centeredIncSmallBetaC m p - centeredIncSmallBetaC d p‖ ≤ 3 * exp (-d)` uniformly on `OmegaSmallBeta`.
2. **Joint Complex & Real Analyticity (`analyticOnNhd_smallBetaC`):**
   Both `procaFreeEnergySmallBetaC` and `ghFreeEnergySmallBetaC` satisfy `AnalyticOnNhd ℂ` on
   `OmegaSmallBeta`, and agree with `procaFreeEnergySmallBeta` and `ghFreeEnergySmallBeta` on the
   entire real slice `{p : ℝ × ℝ | ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBeta}`.
3. **Thermodynamic Limit & Boundary-Condition Independence (`tendsto_freeEnergySmallBeta_of_mem_omega`):**
   For every real `(β, κ)` in the real slice of `OmegaSmallBeta` (hence all `(β, κ) ∈ StripSmallBeta`),
   every growing 4D box sequence (`∀ ρ, L_k ρ → ∞`), and every fixed boundary condition
   `(E_bdry k, U_bdry k)`, `(1 / ∏ L_k) log Z → freeEnergySmallBeta`.
4. **Exact `β = 0` Benchmark (`freeEnergySmallBeta_zero_beta`):**
   `procaFreeEnergySmallBeta (0, κ) = 4 * Real.log (2 * Real.cosh κ)` and
   `ghFreeEnergySmallBeta (0, κ) = Real.log 2 + 4 * Real.log (2 * Real.cosh κ)` for all `κ ∈ ℝ`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

private lemma exp_quarter_sub_one_le_half : Real.exp (1 / 4) - 1 ≤ 1 / 2 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hLe : Real.exp (1 / 4) ≤ 3 / 2 := by
    by_contra hGt; push Not at hGt
    have : (3 / 2 : ℝ) ^ 4 < (Real.exp (1 / 4)) ^ 4 := pow_lt_pow_left₀ hGt (by norm_num) (by norm_num)
    rw [h4] at this; norm_num at this; linarith
  linarith

private lemma differentiableAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun ζ => ∏ i ∈ s, f i ζ) z := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a t ha ih =>
    have hEq : (fun ζ => ∏ i ∈ insert a t, f i ζ) = fun ζ => f a ζ * ∏ i ∈ t, f i ζ :=
      funext fun ζ => Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Generic complex centered increment for a `PlaqPolymerSystem4D` with complex activity `zC`. -/
def centeredIncPlaqC (S : PlaqPolymerSystem4D) (zC : S.P → ℂ) (d : ℕ) : ℂ :=
  let Λ := S.boxPolymers (centeredBox d).lo (centeredBox d).L
  let B := lexLe S.anchor Λ 0
  let T := lexEq S.anchor Λ 0;
  -(Complex.log (polymerZ S.incompat zC (B \ T) / polymerZ S.incompat zC B))

private lemma plaqC_ratio_in_half_ball (S : PlaqPolymerSystem4D) (zC : S.P → ℂ) (d : ℕ)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat zC S.a S.b (S.polymersIn U))
    (hOrig : ∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) ≤ 1 / 4) :
    let Λ := S.boxPolymers (centeredBox d).lo (centeredBox d).L
    let B := lexLe S.anchor Λ 0
    let T := lexEq S.anchor Λ 0
    ‖polymerZ S.incompat zC (B \ T) / polymerZ S.incompat zC B - 1‖ ≤ 1 / 2 := by
  intro Λ B T
  have hDecB := (hKP (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)
  have hSub : T ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have h1 := polymerZ_sdiff_ratio_sub_one_le S.incompat_refl S.incompat_symm hDecB.toKoteckyPreissCond hSub
  have hSumLe : ∑ γ ∈ T, ‖zC γ‖ * Real.exp (S.a γ) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold PlaqPolymerSystem4D.b; linarith [Nat.cast_nonneg (α := ℝ) (S.plaqs γ).card]))
      (norm_nonneg _)).trans (hOrig _)
  exact h1.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hSumLe) 1).trans exp_quarter_sub_one_le_half)

private lemma norm_centeredIncPlaqC_sub_le (S : PlaqPolymerSystem4D) (zC : S.P → ℂ)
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
    set zBTB := polymerZ S.incompat zC (B \ TB)
    set zBTA := polymerZ S.incompat zC (B \ TA)
    set zB := polymerZ S.incompat zC B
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
          (Real.exp (∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ)) *
            Real.exp (∑ γ ∈ E, ‖zC γ‖ * Real.exp (S.a γ))) := by linarith [hProd]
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
            calc _ = ‖zC γ‖ * Real.exp (S.a γ) *
                  ((1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ))) := by ring
              _ ≤ ‖zC γ‖ * Real.exp (S.a γ) * (Real.exp (-(d : ℝ)) * Real.exp (S.b γ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (‖zC γ‖ * Real.exp (S.a γ + S.b γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, ‖zC γ‖ * Real.exp (S.a γ + S.b γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTA : Real.exp (∑ γ ∈ TA, ‖zC γ‖ * Real.exp (S.a γ)) ≤ Real.exp (1 / 4) :=
      Real.exp_le_exp.mpr hSumTAx
    calc _ ≤ 2 * ((1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) :=
          hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpTA (Real.exp_nonneg _) (by positivity))
      _ = 2 * (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by ring
  set u : ℂ := polymerZ S.incompat zC (B \ TB) / polymerZ S.incompat zC B
  set v : ℂ := polymerZ S.incompat zC (A \ TA) / polymerZ S.incompat zC A
  have hDiffUV : ‖u - v‖ ≤ (3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    set w : ℂ := polymerZ S.incompat zC (B \ TA) / polymerZ S.incompat zC B
    have hTri : ‖u - v‖ ≤ ‖u - w‖ + ‖w - v‖ := by rw [show u - v = (u - w) + (w - v) by ring]; exact norm_add_le _ _
    linarith
  have hLogDiff := norm_complex_log_sub_le (plaqC_ratio_in_half_ball S zC m hKP hOrig)
    (plaqC_ratio_in_half_ball S zC d hKP hOrig)
  have hExp32 : Real.exp (1 / 4) ≤ 3 / 2 := by linarith [exp_quarter_sub_one_le_half]
  change ‖-(Complex.log u) - -(Complex.log v)‖ ≤ _
  rw [show -(Complex.log u) - -(Complex.log v) = -(Complex.log u - Complex.log v) by ring, norm_neg]
  calc ‖Complex.log u - Complex.log v‖ ≤ 2 * ‖u - v‖ := hLogDiff
    _ ≤ 2 * ((3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ))) := mul_le_mul_of_nonneg_left hDiffUV (by norm_num)
    _ ≤ 3 * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]

/-- Complex centered local free-energy increment on `[-d, d]⁴` for the small-`β` polymer system. -/
def centeredIncSmallBetaC (d : ℕ) (p : ℂ × ℂ) : ℂ :=
  centeredIncPlaqC (ghSmallBetaSystem 0 0) (zSmallBetaC p) d

/-- Complex infinite-volume polymer free-energy density on `OmegaSmallBeta`. -/
def polyFreeEnergySmallBetaC (p : ℂ × ℂ) : ℂ :=
  limUnder atTop (fun d => centeredIncSmallBetaC d p)

/-- Complex infinite-volume unitary-gauge (Proca) free-energy density per site on `OmegaSmallBeta`. -/
def procaFreeEnergySmallBetaC (p : ℂ × ℂ) : ℂ :=
  4 * Complex.log (2 * Complex.cosh p.2) + 6 * Complex.log (Complex.cosh p.1) + polyFreeEnergySmallBetaC p

/-- Complex infinite-volume full gauge–Higgs free-energy density per site on `OmegaSmallBeta`. -/
def ghFreeEnergySmallBetaC (p : ℂ × ℂ) : ℂ :=
  Complex.log 2 + procaFreeEnergySmallBetaC p

/-- Real infinite-volume unitary-gauge (Proca) free-energy density per site on the small-`β` real slice. -/
def procaFreeEnergySmallBeta (p : ℝ × ℝ) : ℝ :=
  4 * Real.log (2 * Real.cosh p.2) + 6 * Real.log (Real.cosh p.1) + (ghSmallBetaSystem p.1 p.2).freeEnergyDensity

/-- Real infinite-volume full gauge–Higgs free-energy density per site on the small-`β` real slice. -/
def ghFreeEnergySmallBeta (p : ℝ × ℝ) : ℝ :=
  Real.log 2 + procaFreeEnergySmallBeta p

private lemma smallBeta_kpDecay_system {p : ℂ × ℂ} (hp : p ∈ OmegaSmallBeta) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (ghSmallBetaSystem 0 0).incompat (zSmallBetaC p)
      (ghSmallBetaSystem 0 0).a (ghSmallBetaSystem 0 0).b ((ghSmallBetaSystem 0 0).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4,
      ∑ γ ∈ lexEq (ghSmallBetaSystem 0 0).anchor ((ghSmallBetaSystem 0 0).polymersIn U) 0,
        ‖zSmallBetaC p γ‖ * Real.exp ((ghSmallBetaSystem 0 0).a γ + (ghSmallBetaSystem 0 0).b γ) ≤ 1 / 4) :=
  smallBeta_kpDecay_and_origin hp

/-- Uniform exponential Cauchy bound for `centeredIncSmallBetaC d` across ALL of `OmegaSmallBeta`. -/
theorem norm_centeredIncSmallBetaC_sub_le {p : ℂ × ℂ} (hp : p ∈ OmegaSmallBeta) {d m : ℕ} (hdm : d ≤ m) :
    ‖centeredIncSmallBetaC m p - centeredIncSmallBetaC d p‖ ≤ 3 * Real.exp (-(d : ℝ)) := by
  have ⟨hKP, hOrig⟩ := smallBeta_kpDecay_system hp
  exact norm_centeredIncPlaqC_sub_le (ghSmallBetaSystem 0 0) (zSmallBetaC p) hKP hOrig hdm

private lemma analyticOnNhd_plaqC (S : PlaqPolymerSystem4D) (zC : ℂ × ℂ → S.P → ℂ)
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
        · exact lt_of_le_of_lt ((norm_centeredIncPlaqC_sub_le S (zC p) (hKP p hp) (hOrig p hp) hnm).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
        · rw [norm_sub_rev]
          exact lt_of_le_of_lt ((norm_centeredIncPlaqC_sub_le S (zC p) (hKP p hp) (hOrig p hp) hmn).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
      rw [hL.limUnder_eq]; intro d; rw [norm_sub_rev]
      exact le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hL)
        (Filter.eventually_atTop.mpr ⟨d, fun m hm => norm_centeredIncPlaqC_sub_le S (zC p) (hKP p hp) (hOrig p hp) hm⟩)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hExp0.eventually (gt_mem_nhds hε))
    exact Filter.eventually_atTop.mpr ⟨N, fun d hd p hp => by
      rw [dist_eq_norm, norm_sub_rev]; exact (hLimAll p hp d).trans_lt (hN d hd)⟩
  have hPolyZCont : ∀ (U : Finset S.P), ContinuousOn (fun p => polymerZ S.incompat (zC p) U) Ω := fun U => by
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
        (plaqC_ratio_in_half_ball S (zC p) d (hKP p hp) (hOrig p hp)))).continuousAt
    exact (ContinuousAt.comp_continuousWithinAt (f := fun q => polymerZ S.incompat (zC q) (B \ T) / polymerZ S.incompat (zC q) B)
      hLogCont hRatioCont).neg
  have hDiff1 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => centeredIncPlaqC S (zC (z, w)) d) (ball a R) := fun d a b R _ hSub w hw z hz => by
    have hzw : (z, w) ∈ Ω := hSub ⟨ball_subset_closedBall hz, hw⟩
    let B := lexLe S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U : Finset S.P, DifferentiableAt ℂ (fun ζ => polymerZ S.incompat (zC (ζ, w)) U) z := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod _ fun γ _ => hzDiff1 γ (z, w) hzw
    have hZne : polymerZ S.incompat (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero S.incompat_refl S.incompat_symm
        ((hKP (z, w) hzw (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hLogDiff := (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
      (plaqC_ratio_in_half_ball S (zC (z, w)) d (hKP (z, w) hzw) (hOrig (z, w) hzw)))).differentiableAt
    exact ((hLogDiff.comp z ((hPDiff (B \ T)).div (hPDiff B) hZne)).neg).differentiableWithinAt
  have hDiff2 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => centeredIncPlaqC S (zC (z, w)) d) (ball b R) := fun d a b R _ hSub z hz w hw => by
    have hzw : (z, w) ∈ Ω := hSub ⟨hz, ball_subset_closedBall hw⟩
    let B := lexLe S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U : Finset S.P, DifferentiableAt ℂ (fun η => polymerZ S.incompat (zC (z, η)) U) w := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod _ fun γ _ => hzDiff2 γ (z, w) hzw
    have hZne : polymerZ S.incompat (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero S.incompat_refl S.incompat_symm
        ((hKP (z, w) hzw (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hLogDiff := (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
      (plaqC_ratio_in_half_ball S (zC (z, w)) d (hKP (z, w) hzw) (hOrig (z, w) hzw)))).differentiableAt
    exact ((hLogDiff.comp w ((hPDiff (B \ T)).div (hPDiff B) hZne)).neg).differentiableWithinAt
  exact analyticOnNhd_of_tendstoUniformlyOn_polydiscs hΩ (fun a b R _ hSub => hUnif.mono hSub) hContInc hDiff1 hDiff2

/-- **Joint Complex Analyticity on `OmegaSmallBeta`:** Both `procaFreeEnergySmallBetaC` and
`ghFreeEnergySmallBetaC` are `AnalyticOnNhd ℂ` on the open complex domain `OmegaSmallBeta`. -/
theorem analyticOnNhd_smallBetaC :
    AnalyticOnNhd ℂ polyFreeEnergySmallBetaC OmegaSmallBeta ∧
    AnalyticOnNhd ℂ procaFreeEnergySmallBetaC OmegaSmallBeta ∧
    AnalyticOnNhd ℂ ghFreeEnergySmallBetaC OmegaSmallBeta := by
  have hCtanh1Cont : ContinuousOn (fun p : ℂ × ℂ => ctanh p.1) OmegaSmallBeta := fun p hp =>
    ((differentiableAt_ctanh_of_im_lt_quarter hp.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hCtanh2Cont : ContinuousOn (fun p : ℂ × ℂ => ctanh p.2) OmegaSmallBeta := fun p hp =>
    ((differentiableAt_ctanh_of_im_lt_quarter hp.2.1).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  have hPolyAnalytic : AnalyticOnNhd ℂ polyFreeEnergySmallBetaC OmegaSmallBeta :=
    analyticOnNhd_plaqC (ghSmallBetaSystem 0 0) zSmallBetaC OmegaSmallBeta isOpen_omegaSmallBeta
      (fun _ hp => (smallBeta_kpDecay_system hp).1) (fun _ hp => (smallBeta_kpDecay_system hp).2)
      (fun γ => (hCtanh1Cont.pow _).mul (hCtanh2Cont.pow _))
      (fun γ p hp => by
        unfold zSmallBetaC; dsimp only
        exact ((differentiableAt_ctanh_of_im_lt_quarter hp.1).pow _).fun_mul (differentiableAt_const _))
      (fun γ p hp => by
        unfold zSmallBetaC; dsimp only
        exact (differentiableAt_const _).fun_mul ((differentiableAt_ctanh_of_im_lt_quarter hp.2.1).pow _))
  have hLogAn : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd (fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hCoshAn : AnalyticOnNhd ℂ Complex.cosh Set.univ :=
    differentiable_complex_cosh.differentiableOn.analyticOnNhd isOpen_univ
  have hLogCosh1 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Complex.log (Complex.cosh p.1)) OmegaSmallBeta := fun p hp => by
    have hC1 : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.cosh q.1) p :=
      AnalyticAt.comp (g := Complex.cosh) (f := Prod.fst) (hCoshAn p.1 (Set.mem_univ _)) (analyticAt_fst (𝕜 := ℂ))
    exact AnalyticAt.comp (g := Complex.log) (f := fun q : ℂ × ℂ => Complex.cosh q.1)
      (hLogAn (Complex.cosh p.1) (cosh_mem_slitPlane_of_im_lt_quarter hp.1)) hC1
  have hLogCosh2 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Complex.log (2 * Complex.cosh p.2)) OmegaSmallBeta := fun p hp => by
    have hC2 : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.cosh q.2) p :=
      AnalyticAt.comp (g := Complex.cosh) (f := Prod.snd) (hCoshAn p.2 (Set.mem_univ _)) (analyticAt_snd (𝕜 := ℂ))
    have h2C2 : AnalyticAt ℂ (fun q : ℂ × ℂ => (2 : ℂ) * Complex.cosh q.2) p :=
      (analyticAt_const (v := (2 : ℂ))).mul hC2
    exact AnalyticAt.comp (g := Complex.log) (f := fun q : ℂ × ℂ => (2 : ℂ) * Complex.cosh q.2)
      (hLogAn (2 * Complex.cosh p.2) (two_mul_cosh_mem_slitPlane_of_im_lt_quarter hp.2.1)) h2C2
  have hProcaAnalytic : AnalyticOnNhd ℂ procaFreeEnergySmallBetaC OmegaSmallBeta :=
    ((analyticOnNhd_const.mul hLogCosh2).add (analyticOnNhd_const.mul hLogCosh1)).add hPolyAnalytic
  exact ⟨hPolyAnalytic, hProcaAnalytic, analyticOnNhd_const.add hProcaAnalytic⟩

private lemma ghSmallBetaSystem_kp_real {β κ : ℝ} (hp : ((β : ℂ), (κ : ℂ)) ∈ OmegaSmallBeta) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (ghSmallBetaSystem β κ).incompat
      (ghSmallBetaSystem β κ).zC (ghSmallBetaSystem β κ).a (ghSmallBetaSystem β κ).b
      ((ghSmallBetaSystem β κ).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq (ghSmallBetaSystem β κ).anchor ((ghSmallBetaSystem β κ).polymersIn U) 0,
      |(ghSmallBetaSystem β κ).zR γ| * Real.exp ((ghSmallBetaSystem β κ).a γ + (ghSmallBetaSystem β κ).b γ) ≤ 1 / 4) := by
  have ⟨hKP, hOrig⟩ := smallBeta_kpDecay_and_origin hp
  refine ⟨fun U => ?_, fun U => ?_⟩
  · change KoteckyPreissDecayCond incompatPlaq (fun γ : PlaqClusterZ4 => (zSmallBetaR β κ γ : ℂ))
      aPlaq bPlaq (clustersIn U)
    have hEqZ : (fun γ : PlaqClusterZ4 => (zSmallBetaR β κ γ : ℂ)) = zSmallBetaC ((β : ℂ), (κ : ℂ)) :=
      funext (zSmallBetaR_ofReal β κ)
    rw [hEqZ]; exact hKP U
  · change ∑ γ ∈ lexEq anchorPlaq (clustersIn U) 0,
      |zSmallBetaR β κ γ| * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 4
    have hEqN : ∀ γ : PlaqClusterZ4, |zSmallBetaR β κ γ| = ‖zSmallBetaC ((β : ℂ), (κ : ℂ)) γ‖ := fun γ => by
      rw [← zSmallBetaR_ofReal, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hEqN]; exact hOrig U

lemma procaFreeEnergySmallBeta_eq_re {p : ℝ × ℝ} (hp : ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBeta) :
    procaFreeEnergySmallBeta p = (procaFreeEnergySmallBetaC ((p.1 : ℂ), (p.2 : ℂ))).re := by
  have ⟨hKPr, hOrigR⟩ := ghSmallBetaSystem_kp_real hp
  have hIncEq : ∀ d : ℕ, centeredIncSmallBetaC d ((p.1 : ℂ), (p.2 : ℂ)) =
      (((ghSmallBetaSystem p.1 p.2).centeredIncrement d : ℝ) : ℂ) := fun d => by
    let Λ : Finset PlaqClusterZ4 := clustersIn (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)
    let B : Finset PlaqClusterZ4 := lexLe anchorPlaq Λ 0
    let T : Finset PlaqClusterZ4 := lexEq anchorPlaq Λ 0
    have hZ : ∀ U : Finset PlaqClusterZ4,
        polymerZ incompatPlaq (zSmallBetaC ((p.1 : ℂ), (p.2 : ℂ))) U =
          ((polymerZR incompatPlaq (zSmallBetaR p.1 p.2) U : ℝ) : ℂ) := fun U => by
      rw [polymerZR_ofReal]; congr 1; funext γ; exact (zSmallBetaR_ofReal p.1 p.2 γ).symm
    change -(Complex.log (polymerZ incompatPlaq (zSmallBetaC ((p.1 : ℂ), (p.2 : ℂ))) (B \ T) /
      polymerZ incompatPlaq (zSmallBetaC ((p.1 : ℂ), (p.2 : ℂ))) B)) =
      ((-(Real.log (polymerZR incompatPlaq (zSmallBetaR p.1 p.2) (B \ T) /
        polymerZR incompatPlaq (zSmallBetaR p.1 p.2) B)) : ℝ) : ℂ)
    rw [hZ (B \ T), hZ B, ← Complex.ofReal_div]
    have hKPd : KoteckyPreissCond incompatPlaq (fun γ : PlaqClusterZ4 => (zSmallBetaR p.1 p.2 γ : ℂ)) aPlaq B :=
      ((hKPr (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)).mono (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hPos1 : 0 < polymerZR incompatPlaq (zSmallBetaR p.1 p.2) (B \ T) :=
      (polymerZR_pos_and_erase_bounds incompatPlaq_refl incompatPlaq_symm hKPd (B \ T) Finset.sdiff_subset).1
    have hPos2 : 0 < polymerZR incompatPlaq (zSmallBetaR p.1 p.2) B :=
      (polymerZR_pos_and_erase_bounds incompatPlaq_refl incompatPlaq_symm hKPd B Finset.Subset.rfl).1
    rw [← Complex.ofReal_log (div_pos hPos1 hPos2).le, Complex.ofReal_neg]
  have hLimReal := ((ghSmallBetaSystem p.1 p.2).tendsto_centeredIncrement (by norm_num) hKPr hOrigR).1
  have hLimC : Tendsto (fun d => centeredIncSmallBetaC d ((p.1 : ℂ), (p.2 : ℂ))) atTop
      (𝓝 (((ghSmallBetaSystem p.1 p.2).freeEnergyDensity : ℝ) : ℂ)) := by
    simp_rw [hIncEq]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hLimReal
  have hPolyEq : polyFreeEnergySmallBetaC ((p.1 : ℂ), (p.2 : ℂ)) =
      (((ghSmallBetaSystem p.1 p.2).freeEnergyDensity : ℝ) : ℂ) := hLimC.limUnder_eq
  unfold procaFreeEnergySmallBeta procaFreeEnergySmallBetaC
  have h2Cosh : (2 : ℂ) * Complex.cosh (p.2 : ℂ) = (((2 * Real.cosh p.2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_cosh]; push_cast; rfl
  rw [hPolyEq, h2Cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (Real.cosh_pos p.1).le]
  simp

lemma ghFreeEnergySmallBeta_eq_re {p : ℝ × ℝ} (hp : ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBeta) :
    ghFreeEnergySmallBeta p = (ghFreeEnergySmallBetaC ((p.1 : ℂ), (p.2 : ℂ))).re := by
  unfold ghFreeEnergySmallBeta ghFreeEnergySmallBetaC
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [Complex.add_re, ← procaFreeEnergySmallBeta_eq_re hp, h2, ← Complex.ofReal_log (by norm_num),
    Complex.ofReal_re]

/-- **Thermodynamic Limit & BC Independence on the Small-`β` Open Real Slice:**
For EVERY real `(β, κ)` with `((β : ℂ), (κ : ℂ)) ∈ OmegaSmallBeta`, EVERY growing box sequence,
and EVERY fixed boundary condition `(E_bdry k, U_bdry k)`, the per-site free-energy densities
converge to `procaFreeEnergySmallBeta (β, κ)` and `ghFreeEnergySmallBeta (β, κ)`. -/
theorem tendsto_freeEnergySmallBeta_of_mem_omega {β κ : ℝ} (hp : ((β : ℂ), (κ : ℂ)) ∈ OmegaSmallBeta)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) ∧
    Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergySmallBeta (β, κ))) ∧
    (∀ (E_bdry : ∀ k, Finset (Link4D (LSeq k))) (_ : ∀ k, E_bdry k ⊆ boxBoundaryLinks (LSeq k))
      (U_bdry : ∀ k, Z2Config4D (LSeq k)),
      Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) ∧
      Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (ghFreeEnergySmallBeta (β, κ)))) := by
  have ⟨hKPr, hOrigR⟩ := ghSmallBetaSystem_kp_real hp
  have hPoly := (ghSmallBetaSystem β κ).tendsto_log_polymerZR_div_volume (by norm_num) hKPr hOrigR LSeq hGrow
  have hLinkR := tendsto_card_link4D_div_volume LSeq hGrow
  have hPlaqR := tendsto_card_plaq4D_div_volume LSeq hGrow
  have hSiteR := tendsto_card_site4D_div_volume LSeq hGrow
  have hProca : Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) := by
    refine (((hLinkR.mul_const (Real.log (2 * Real.cosh κ))).add (hPlaqR.mul_const (Real.log (Real.cosh β)))).add hPoly).congr fun k => ?_
    have hPpos : 0 < polymerZR (ghSmallBetaSystem β κ).incompat (ghSmallBetaSystem β κ).zR
        ((ghSmallBetaSystem β κ).boxPolymers 0 (LSeq k)) :=
      (polymerZR_pos_and_erase_bounds (ghSmallBetaSystem β κ).incompat_refl
        (ghSmallBetaSystem β κ).incompat_symm (hKPr (shiftedBoxPlaqs 0 (LSeq k))).toKoteckyPreissCond _ Finset.Subset.rfl).1
    change _ = Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))
    rw [partitionFnProca4D_eq_smallBeta_polymerZR,
      Real.log_mul (mul_pos (pow_pos (by positivity) _) (pow_pos (Real.cosh_pos β) _)).ne' hPpos.ne',
      Real.log_mul (pow_pos (by positivity) _).ne' (pow_pos (Real.cosh_pos β) _).ne',
      Real.log_pow, Real.log_pow, add_div, add_div, mul_div_right_comm, mul_div_right_comm]
  have hGH : Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergySmallBeta (β, κ))) := by
    have hSum := (hSiteR.mul_const (Real.log 2)).add hProca
    rw [one_mul] at hSum
    refine hSum.congr fun k => ?_
    rw [partitionFnGH4D_eq_unitary_gauge, Real.log_mul (by positivity) (partitionFnProca4D_pos _ _ _).ne',
      Real.log_pow, add_div, mul_div_right_comm]
  refine ⟨hProca, hGH, fun E_bdry hEsub U_bdry => ?_⟩
  have hDiff0 : Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) -
      Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 0) := by
    have hBdry0 := (tendsto_card_boxBoundaryLinks_div_volume LSeq hGrow).const_mul (12 * |β| + 2 * |κ| + Real.log 2)
    rw [mul_zero] at hBdry0
    refine squeeze_zero_norm' ?_ hBdry0
    filter_upwards [Filter.eventually_all.mpr fun ρ => (tendsto_atTop.mp (hGrow ρ)) 1] with k hk
    have hVpos : 0 < ∏ ρ : Fin 4, (LSeq k ρ : ℝ) := Finset.prod_pos fun ρ _ => Nat.cast_pos.mpr (by have := hk ρ; omega)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hVpos]
    calc _ ≤ ((12 * |β| + 2 * |κ| + Real.log 2) * ((E_bdry k).card : ℝ)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) :=
          div_le_div_of_nonneg_right (abs_log_partitionFnProcaBC4D_sub_free_le _ _ _ _ _) hVpos.le
      _ ≤ ((12 * |β| + 2 * |κ| + Real.log 2) * ((boxBoundaryLinks (LSeq k)).card : ℝ)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) := by
          gcongr; exact hEsub k
      _ = _ := by ring
  have hProcaBC : Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) := by
    have h := hDiff0.add hProca; rw [zero_add] at h; exact h.congr fun k => by ring
  have hGHBC : Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergySmallBeta (β, κ))) := by
    have hSum := (hSiteR.mul_const (Real.log 2)).add hProcaBC
    rw [one_mul] at hSum
    refine hSum.congr fun k => ?_
    rw [partitionFnGHBC4D, Real.log_mul (by positivity) (partitionFnProcaBC4D_pos _ _ _ _ _).ne',
      Real.log_pow, add_div, mul_div_right_comm]
  exact ⟨hProcaBC, hGHBC⟩

/-- **Thermodynamic Limit & BC Independence on `StripSmallBeta`.** -/
theorem tendsto_freeEnergySmallBeta {β κ : ℝ} (hMem : (β, κ) ∈ StripSmallBeta)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) ∧
    Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergySmallBeta (β, κ))) ∧
    (∀ (E_bdry : ∀ k, Finset (Link4D (LSeq k))) (_ : ∀ k, E_bdry k ⊆ boxBoundaryLinks (LSeq k))
      (U_bdry : ∀ k, Z2Config4D (LSeq k)),
      Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (procaFreeEnergySmallBeta (β, κ))) ∧
      Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (ghFreeEnergySmallBeta (β, κ)))) :=
  tendsto_freeEnergySmallBeta_of_mem_omega (stripSmallBeta_subset_omegaSmallBeta hMem) LSeq hGrow

/-- **Exact `β = 0` Benchmark Identity:** In unitary gauge, the per-site infinite-volume
free-energy density at `β = 0` equals `4 * Real.log (2 * Real.cosh κ)` identically for all `κ ∈ ℝ`
(and `Real.log 2 + 4 * Real.log (2 * Real.cosh κ)` for the full gauge–Higgs partition function). -/
theorem freeEnergySmallBeta_zero_beta (κ : ℝ) :
    procaFreeEnergySmallBeta (0, κ) = 4 * Real.log (2 * Real.cosh κ) ∧
    ghFreeEnergySmallBeta (0, κ) = Real.log 2 + 4 * Real.log (2 * Real.cosh κ) := by
  have hZ0 : ∀ γ : PlaqClusterZ4, zSmallBetaR 0 κ γ = 0 := fun γ => by
    unfold zSmallBetaR
    rw [Real.tanh_zero, zero_pow (Finset.card_pos.mpr γ.nonempty).ne', zero_mul]
  have hPoly1 : ∀ U : Finset PlaqClusterZ4, polymerZR incompatPlaq (zSmallBetaR 0 κ) U = 1 := fun U => by
    unfold polymerZR
    have hEmptyMem : (∅ : Finset PlaqClusterZ4) ∈ U.powerset.filter (IsCompatible incompatPlaq) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [Finset.sum_eq_single (∅ : Finset PlaqClusterZ4)]
    · exact Finset.prod_empty
    · intro Γ _ hne
      obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.prod_eq_zero hγ (hZ0 γ)
    · intro hAbs; exact absurd hEmptyMem hAbs
  have hInc0 : ∀ d : ℕ, (ghSmallBetaSystem 0 κ).centeredIncrement d = 0 := fun d => by
    let Λ : Finset PlaqClusterZ4 := clustersIn (shiftedBoxPlaqs (centeredBox d).lo (centeredBox d).L)
    let B : Finset PlaqClusterZ4 := lexLe anchorPlaq Λ 0
    let T : Finset PlaqClusterZ4 := lexEq anchorPlaq Λ 0
    change -(Real.log (polymerZR incompatPlaq (zSmallBetaR 0 κ) (B \ T) /
      polymerZR incompatPlaq (zSmallBetaR 0 κ) B)) = 0
    rw [hPoly1 (B \ T), hPoly1 B, div_one, Real.log_one, neg_zero]
  have hDens0 : (ghSmallBetaSystem 0 κ).freeEnergyDensity = 0 := by
    unfold PlaqPolymerSystem4D.freeEnergyDensity
    rw [funext hInc0]; exact tendsto_const_nhds.limUnder_eq
  have hProcaEq : procaFreeEnergySmallBeta (0, κ) = 4 * Real.log (2 * Real.cosh κ) := by
    unfold procaFreeEnergySmallBeta; rw [hDens0, Real.cosh_zero, Real.log_one]; ring
  exact ⟨hProcaEq, by unfold ghFreeEnergySmallBeta; rw [hProcaEq]⟩

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
