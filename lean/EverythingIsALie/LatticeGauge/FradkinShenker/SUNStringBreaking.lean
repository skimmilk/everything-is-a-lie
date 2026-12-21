/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.FradkinShenker.SUNSuperKP

/-!
# Coupled 4D `SU(N)` String Breaking, Deep-Higgs Limit & Fradkin–Shenker Master Theorem

Completes the 4D non-Abelian `SU(N)` (`N ≥ 2`, including `SU(3)`) gauge–Higgs (Fradkin–Shenker)
formalization on arbitrary finite 4D open boxes `L : Fin 4 → ℕ`: real Kotecký–Preiss deletion-ratio
lower bounds (`polymerZ_real_sdiff_ratio_lower`), coupled `β > 0, κ > 0` perimeter-law lower bound
and string breaking (`suN_coupled_fundamental_higgs_perimeter_law`,
`suN_coupled_fundamental_higgs_breaks_area_law`), exact deep-Higgs limit (`κ → ∞`,
`tendsto_fundEigenvalue_atTop`, `tendsto_wilsonExpectGH4D_atTop`), concrete `SU(3)` benchmark
(`su3_fradkin_shenker_gauge_higgs_benchmark`), and all-`N ≥ 2` master theorem
(`fradkin_shenker_4d_suN_gauge_higgs_master`).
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
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm plaqSetEdges)
noncomputable section

private abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Real Kotecký–Preiss Positivity & Two-Sided Deletion-Ratio Lower Bounds -/

section RealKoteckyPreiss
variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

lemma polymerZ_real_eq_ofReal (z : P → ℝ) (Λ : Finset P) :
    polymerZ incompat (fun γ => (z γ : ℂ)) Λ = ((polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re : ℂ) := by
  have hR : polymerZ incompat (fun γ => (z γ : ℂ)) Λ =
      ((∑ Γ ∈ Λ.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, z γ : ℝ) : ℂ) := by
    rw [polymerZ, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun Γ _ => (Complex.ofReal_prod _ _).symm
  rw [hR, Complex.ofReal_re]

private lemma exp_neg_le_one_sub_mul_exp_neg' (x : ℝ) : Real.exp (-x) ≤ 1 - x * Real.exp (-x) := by
  have hmul : (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith

theorem polymerZ_real_pos_and_erase_lower (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁) {z : P → ℝ} {a : P → ℝ} {Λ : Finset P}
    (hKP : KoteckyPreissCond incompat (fun γ => (z γ : ℂ)) a Λ) :
    ∀ B ⊆ Λ, 0 < (polymerZ incompat (fun γ => (z γ : ℂ)) B).re ∧
      ∀ γ₀ ∈ B,
        Real.exp (-(|z γ₀| * Real.exp (a γ₀))) ≤
          (polymerZ incompat (fun γ => (z γ : ℂ)) B).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (B.erase γ₀)).re ∧
        Real.exp (-(|z γ₀| * Real.exp (a γ₀))) ≤
          (polymerZ incompat (fun γ => (z γ : ℂ)) (B.erase γ₀)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) B).re := by
  intro B
  induction hN : B.card using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    intro hBΛ; by_cases hEmpty : B = ∅
    · subst hEmpty; simp [polymerZ_empty]
    · have hStep : ∀ γ₀ ∈ B, 0 < (polymerZ incompat (fun γ => (z γ : ℂ)) B).re ∧
          Real.exp (-(|z γ₀| * Real.exp (a γ₀))) ≤ (polymerZ incompat (fun γ => (z γ : ℂ)) B).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (B.erase γ₀)).re ∧
          Real.exp (-(|z γ₀| * Real.exp (a γ₀))) ≤ (polymerZ incompat (fun γ => (z γ : ℂ)) (B.erase γ₀)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) B).re := fun γ₀ hγ₀ => by
        set B' := B.erase γ₀; set Nb := closedNbhd incompat B γ₀
        have hB'Λ : B' ⊆ Λ := (Finset.erase_subset γ₀ B).trans hBΛ
        have hB'pos : 0 < (polymerZ incompat (fun γ => (z γ : ℂ)) B').re :=
          (ih B'.card (hN ▸ Finset.card_erase_lt_of_mem hγ₀) B' rfl hB'Λ).1
        have hKP' := hKP.mono hB'Λ
        have hSubNb : Nb.erase γ₀ ⊆ B' := fun γ hγ => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hγ).1, closedNbhd_subset B γ₀ (Finset.mem_erase.mp hγ).2⟩
        have hRatioY : ‖polymerZ incompat (fun γ => (z γ : ℂ)) (B \ Nb) / polymerZ incompat (fun γ => (z γ : ℂ)) B'‖ ≤
            Real.exp (∑ γ ∈ Nb.erase γ₀, ‖(z γ : ℂ)‖ * Real.exp (a γ)) := by
          have hEq : B \ Nb = B' \ Nb.erase γ₀ := by
            ext γ; simp only [Finset.mem_sdiff, Finset.mem_erase, B']
            exact ⟨fun ⟨hB, hN⟩ => ⟨⟨fun h => hN (h ▸ mem_closedNbhd_self hRefl hγ₀), hB⟩, fun ⟨_, hn⟩ => hN hn⟩,
              fun ⟨⟨hne, hB⟩, hN⟩ => ⟨hB, fun hn => hN ⟨hne, hn⟩⟩⟩
          rw [hEq]; exact polymerZ_sdiff_ratio_le hRefl hSymm hKP' hSubNb
        set x : ℝ := |z γ₀| * Real.exp (a γ₀); have hx0 : 0 ≤ x := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
        have hxy : x + ∑ γ ∈ Nb.erase γ₀, ‖(z γ : ℂ)‖ * Real.exp (a γ) ≤ a γ₀ := by
          have hSum := Finset.sum_le_sum_of_subset_of_nonneg (closedNbhd_mono (incompat := incompat) hBΛ γ₀)
            fun γ _ _ => mul_nonneg (norm_nonneg (z γ : ℂ)) (Real.exp_nonneg (a γ))
          rw [← Finset.add_sum_erase Nb _ (mem_closedNbhd_self hRefl hγ₀)] at hSum
          simpa only [x, Complex.norm_real, Real.norm_eq_abs] using hSum.trans (hKP.2 γ₀ (hBΛ hγ₀))
        set w : ℂ := (z γ₀ : ℂ) * (polymerZ incompat (fun γ => (z γ : ℂ)) (B \ Nb) / polymerZ incompat (fun γ => (z γ : ℂ)) B')
        have hwNorm : ‖w‖ ≤ x * Real.exp (-x) := by
          calc ‖w‖ = |z γ₀| * ‖polymerZ incompat (fun γ => (z γ : ℂ)) (B \ Nb) / polymerZ incompat (fun γ => (z γ : ℂ)) B'‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |z γ₀| * Real.exp (∑ γ ∈ Nb.erase γ₀, ‖(z γ : ℂ)‖ * Real.exp (a γ)) := mul_le_mul_of_nonneg_left hRatioY (abs_nonneg _)
            _ = x * Real.exp ((∑ γ ∈ Nb.erase γ₀, ‖(z γ : ℂ)‖ * Real.exp (a γ)) - a γ₀) := by simp only [x]; rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
            _ ≤ x * Real.exp (-x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0
        have hRec := polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm (fun γ => (z γ : ℂ)) hγ₀
        have hB'ne : polymerZ incompat (fun γ => (z γ : ℂ)) B' ≠ 0 := by rw [polymerZ_real_eq_ofReal z B']; exact Complex.ofReal_ne_zero.mpr hB'pos.ne'
        have hDivRe : (polymerZ incompat (fun γ => (z γ : ℂ)) B).re / (polymerZ incompat (fun γ => (z γ : ℂ)) B').re = 1 + w.re := by
          have h := congrArg Complex.re (show polymerZ incompat (fun γ => (z γ : ℂ)) B / polymerZ incompat (fun γ => (z γ : ℂ)) B' = 1 + w by
            rw [hRec, add_div, div_self hB'ne, mul_div_assoc])
          rw [polymerZ_real_eq_ofReal z B, polymerZ_real_eq_ofReal z B', ← Complex.ofReal_div, Complex.ofReal_re, Complex.add_re, Complex.one_re] at h; exact h
        have hwRe : |w.re| ≤ x * Real.exp (-x) := (Complex.abs_re_le_norm w).trans hwNorm
        have hLo : Real.exp (-x) ≤ 1 + w.re := by linarith [(abs_le.mp hwRe).1, exp_neg_le_one_sub_mul_exp_neg' x]
        have hHi : 1 + w.re ≤ Real.exp x := by
          have h1 : x * Real.exp (-x) ≤ x := mul_le_of_le_one_right hx0 (Real.exp_le_one_iff.mpr (by linarith))
          linarith [(abs_le.mp hwRe).2, Real.add_one_le_exp x]
        have hBpos : 0 < (polymerZ incompat (fun γ => (z γ : ℂ)) B).re :=
          (div_pos_iff_of_pos_right hB'pos).mp (lt_of_lt_of_le (Real.exp_pos (-x)) (by linarith))
        refine ⟨hBpos, by rw [hDivRe]; exact hLo, ?_⟩
        rw [show (polymerZ incompat (fun γ => (z γ : ℂ)) B').re / (polymerZ incompat (fun γ => (z γ : ℂ)) B).re =
            ((polymerZ incompat (fun γ => (z γ : ℂ)) B).re / (polymerZ incompat (fun γ => (z γ : ℂ)) B').re)⁻¹ by rw [inv_div], hDivRe, Real.exp_neg]
        exact inv_anti₀ (lt_of_lt_of_le (Real.exp_pos (-x)) hLo) hHi
      obtain ⟨γ₁, hγ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      exact ⟨(hStep γ₁ hγ₁).1, fun γ₀ h => (hStep γ₀ h).2⟩

theorem polymerZ_real_sdiff_ratio_lower (hRefl : ∀ γ, incompat γ γ)
    (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁) {z : P → ℝ} {a : P → ℝ} {Λ S : Finset P}
    (hKP : KoteckyPreissCond incompat (fun γ => (z γ : ℂ)) a Λ) (hSΛ : S ⊆ Λ) :
    Real.exp (-(∑ γ ∈ S, |z γ| * Real.exp (a γ))) ≤
      (polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ \ S)).re ∧
    Real.exp (-(∑ γ ∈ S, |z γ| * Real.exp (a γ))) ≤
      (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ \ S)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re := by
  induction S using Finset.induction_on generalizing Λ with
  | empty => have hpos := (polymerZ_real_pos_and_erase_lower hRefl hSymm hKP Λ Finset.Subset.rfl).1; simp [div_self hpos.ne']
  | insert γ₀ S hγ₀S ih =>
    have hγ₀Λ : γ₀ ∈ Λ := hSΛ (Finset.mem_insert_self γ₀ S)
    have hSΛ' : S ⊆ Λ.erase γ₀ := fun γ hγ => Finset.mem_erase.mpr ⟨fun h => hγ₀S (h ▸ hγ), hSΛ (Finset.mem_insert_of_mem hγ)⟩
    have hKP' := hKP.mono (Finset.erase_subset γ₀ Λ); have hIH := ih hKP' hSΛ'
    have hStep := (polymerZ_real_pos_and_erase_lower hRefl hSymm hKP Λ Finset.Subset.rfl).2 γ₀ hγ₀Λ
    have hpos' := (polymerZ_real_pos_and_erase_lower hRefl hSymm hKP' (Λ.erase γ₀) Finset.Subset.rfl).1
    have hSdiff : Λ \ insert γ₀ S = Λ.erase γ₀ \ S := by ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    rw [hSdiff, Finset.sum_insert hγ₀S, neg_add, Real.exp_add]; refine ⟨?_, ?_⟩
    · rw [show (polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀ \ S)).re =
        ((polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀)).re) *
        ((polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀ \ S)).re) by field_simp [hpos'.ne']]
      exact mul_le_mul hStep.1 hIH.1 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hStep.1)
    · rw [show (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀ \ S)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re =
        ((polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) Λ).re) *
        ((polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀ \ S)).re / (polymerZ incompat (fun γ => (z γ : ℂ)) (Λ.erase γ₀)).re) by field_simp [hpos'.ne']]
      exact mul_le_mul hStep.2 hIH.2 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hStep.2)

end RealKoteckyPreiss

/-! ### 2. Coupled `β > 0, κ > 0` Perimeter-Law Lower Bound & String Breaking -/

section CoupledStringBreaking

/-- **Volume-Uniform Coupled `β > 0, κ > 0` Perimeter-Law Lower Bound (`∀ N ≥ 2`, incl. `SU(3)`):**
for every `(β, κ)` in `InCoupledHiggsWindow N`, every finite 4D box `L`, and every `1 ≤ R ≤ L 0`,
`1 ≤ T ≤ L 3`, the fundamental Wilson loop expectation obeys
`((1 / 2) * fundEigenvalue N κ) ^ (2 * (R + T)) ≤ (wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ).re`. -/
theorem suN_coupled_fundamental_higgs_perimeter_law {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ)
    (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) {β κ : ℝ} (hWin : InCoupledHiggsWindow N β κ) :
    ((1 / 2) * fundEigenvalue N κ) ^ (2 * (R + T)) ≤
      (wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ).re := by
  have hκ : 0 < κ := hWin.2.1
  have hlamP : 0 < fundEigenvalue N κ := (fundEigenvalue_bounds hN hκ).1
  rw [(suN_gaugeHiggs_unitary_gauge N L β κ).2.2 R T hR hT y₀ z₀]
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
  set ls := rectLoopList4D hR hT y₀ z₀
  set SuperTouchB := (SuperBox L ls).filter fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty
  set TouchB := (PolymerBox4D L).filter fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty
  have hProcaNum : (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) ∂μ) =
      (((linkPartition N κ) ^ Fintype.card (Link4D L) : ℝ) : ℂ)⁻¹ *
        ∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L) := by
    rw [show μ = μProdLink4D N L (densityLinkMeasure N (linkWeight N κ) (linkPartition N κ)) from rfl,
      integral_μProdLink4D_density_eq (linkPartition N κ) (continuous_linkWeight N κ)
        (fun u => (linkWeight_pos N κ u).le) rfl (linkPartition_pos N κ),
      Complex.real_smul, Complex.ofReal_inv]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [Complex.real_smul, boltzmannProca4D, procaLinkWeight4D, Complex.ofReal_mul]; ring
  have hProcaDen : (∫ U, boltzmann4D N β U ∂μ) =
      ((linkPartition N κ) ^ Fintype.card (Link4D L))⁻¹ * partitionFnProca4D N L β κ := by
    rw [show μ = μProdLink4D N L (densityLinkMeasure N (linkWeight N κ) (linkPartition N κ)) from rfl,
      integral_μProdLink4D_density_eq (linkPartition N κ) (continuous_linkWeight N κ)
        (fun u => (linkWeight_pos N κ u).le) rfl (linkPartition_pos N κ), smul_eq_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [smul_eq_mul, boltzmannProca4D, procaLinkWeight4D]; ring
  have hZκNe : (((linkPartition N κ) ^ Fintype.card (Link4D L) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (linkPartition_pos N κ).ne')
  have hZβNe : ((linkPartition N β : ℂ) ^ Fintype.card (Plaq4D' L)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
  have hW_eq : wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ =
      (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) ∂μ) / ((∫ U, boltzmann4D N β U ∂μ : ℝ) : ℂ) := by
    unfold wilsonExpectProca4D expectProca4D
    rw [hProcaNum, hProcaDen, Complex.ofReal_mul, Complex.ofReal_inv, mul_div_mul_left _ _ (inv_ne_zero hZκNe)]
  have hSup := wilsonExpectProca4D_eq_superRatio hN L hR1 hT1 hR hT y₀ z₀ (β := β) hκ
  have hDenPoly := partitionFn4D_prod_eq_polymerZ (tiltedLinkMeasure N κ) L β
  have hKP := koteckyPreissCond_superBox_and_touch_bounds hN L hR1 hT1 hR hT y₀ z₀ hWin
  have hActEq : superActivityC N β κ ls = fun S => (superActivity N β κ ls S : ℂ) :=
    funext (superActivityC_eq_ofReal N β κ ls)
  have hDenActEq : polymerActivity4DC_prod (L := L) N (tiltedLinkMeasure N κ) β =
      fun γ => (polymerActivity4D_prod (L := L) N (tiltedLinkMeasure N κ) β γ : ℂ) := rfl
  set Z_num := polymerZ (superIncompat ls) (fun S => (superActivity N β κ ls S : ℂ)) (SuperBox L ls)
  set Z_mid := polymerZ (superIncompat ls) (fun S => (superActivity N β κ ls S : ℂ)) (SuperBox L ls \ SuperTouchB)
  set Z_den := polymerZ (@incompat4D L) (fun γ => (polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ : ℂ)) (PolymerBox4D L)
  have hMidEq : Z_mid = polymerZ (@incompat4D L) (fun γ => (polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ : ℂ)) (PolymerBox4D L \ TouchB) := by
    have h1 := hSup.1; rw [hActEq, hDenActEq] at h1; exact h1
  have hPosMid : 0 < Z_mid.re := (polymerZ_real_pos_and_erase_lower (superIncompat_refl ls) (superIncompat_symm ls) hKP.1 (SuperBox L ls \ SuperTouchB) Finset.sdiff_subset).1
  have hReEq : (wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ).re =
      (fundEigenvalue N κ) ^ (2 * (R + T)) * ((Z_num.re / Z_mid.re) * (Z_mid.re / Z_den.re)) := by
    have hC : wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ =
        (((fundEigenvalue N κ) ^ (2 * (R + T)) * (Z_num.re / Z_den.re) : ℝ) : ℂ) := by
      have hS2 := hSup.2; rw [hActEq] at hS2
      rw [hDenActEq] at hDenPoly
      have hRnum := polymerZ_real_eq_ofReal (incompat := superIncompat ls) (superActivity N β κ ls) (SuperBox L ls)
      have hRden := polymerZ_real_eq_ofReal (incompat := @incompat4D L) (polymerActivity4D_prod N (tiltedLinkMeasure N κ) β) (PolymerBox4D L)
      change Z_num = (Z_num.re : ℂ) at hRnum; change Z_den = (Z_den.re : ℂ) at hRden
      rw [hW_eq, hS2, hDenPoly, mul_assoc, mul_div_mul_left _ _ hZβNe]
      change ((fundEigenvalue N κ : ℂ) ^ (2 * (R + T)) * Z_num) / Z_den = _
      rw [hRnum, hRden]; simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_re, mul_div_assoc]
    rw [hC, Complex.ofReal_re, div_mul_div_cancel₀ hPosMid.ne']
  have hRatio1 : Real.exp (-(1 / 4 : ℝ) * (2 * (R + T) : ℝ)) ≤ Z_num.re / Z_mid.re := by
    have hR := (polymerZ_real_sdiff_ratio_lower (superIncompat_refl ls) (superIncompat_symm ls) hKP.1
      (Finset.filter_subset (fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty) (SuperBox L ls))).1
    exact (Real.exp_le_exp.mpr (by linarith [hKP.2.2.1])).trans hR
  have hRatio2 : Real.exp (-(1 / 4 : ℝ) * (2 * (R + T) : ℝ)) ≤ Z_mid.re / Z_den.re := by
    have hR := (polymerZ_real_sdiff_ratio_lower incompat4D_refl incompat4D_symm hKP.2.1
      (Finset.filter_subset (fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty) (PolymerBox4D L))).2
    rw [← hMidEq] at hR; exact (Real.exp_le_exp.mpr (by linarith [hKP.2.2.2])).trans hR
  have hHalfExp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [hReEq, mul_pow]
  calc (1 / 2 : ℝ) ^ (2 * (R + T)) * fundEigenvalue N κ ^ (2 * (R + T))
      ≤ Real.exp (-(1 / 2 : ℝ)) ^ (2 * (R + T)) * fundEigenvalue N κ ^ (2 * (R + T)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hHalfExp _) (pow_nonneg hlamP.le _)
    _ = fundEigenvalue N κ ^ (2 * (R + T)) * (Real.exp (-(1 / 4 : ℝ) * (2 * (R + T) : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (2 * (R + T) : ℝ))) := by
        rw [mul_comm, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    _ ≤ fundEigenvalue N κ ^ (2 * (R + T)) * ((Z_num.re / Z_mid.re) * (Z_mid.re / Z_den.re)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hRatio1 hRatio2 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hRatio1)) (pow_nonneg hlamP.le _)

/-- **Rigorous Coupled 4D `SU(N)` String Breaking (`∀ N ≥ 2, β > 0, κ > 0` in coupled window):**
no area law `C * exp (-σ * R * T)` can bound the fundamental Wilson loop expectation uniformly
across finite 4D boxes `L` and large `R, T`. -/
theorem suN_coupled_fundamental_higgs_breaks_area_law {N : ℕ} (hN : 2 ≤ N) {β κ C σ : ℝ}
    (hWin : InCoupledHiggsWindow N β κ) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
      (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), M ≤ R → M ≤ T →
      C * Real.exp (-σ * (R * T : ℝ)) < (wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ).re := by
  have hbd := fundEigenvalue_bounds hN hWin.2.1
  have hc0 : 0 < (1 / 2) * fundEigenvalue N κ := by linarith [hbd.1]
  have hc1 : (1 / 2) * fundEigenvalue N κ < 1 := by linarith [lt_of_le_of_lt hbd.2.1 hbd.2.2]
  exact breaks_area_law_of_perimeter_lower
    (F := fun L R T hR hT y₀ z₀ => (wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ).re)
    hc0 hc1 hC hσ fun L R T hR1 hT1 hR hT y₀ z₀ =>
      suN_coupled_fundamental_higgs_perimeter_law hN L R T hR1 hT1 hR hT y₀ z₀ hWin

end CoupledStringBreaking

/-! ### 3. Exact Deep-Higgs Limit (`κ → ∞`) for All `N ≥ 2` -/

section DeepHiggsLimit

private lemma suN_eq_one_of_reTr_eq {N : ℕ} (u : CompactSU N) (h : suNReTr N u = (N : ℝ)) : u = 1 := by
  have hDiagRe : ∀ i : Fin N, (u.1 i i).re = 1 := fun i => by
    have hLe : ∀ k : Fin N, (u.1 k k).re ≤ 1 := fun k => (Complex.abs_re_le_norm _).trans (norm_suN_entry_le_one N u k k) |>.trans (by norm_num) |> fun h' => (abs_le.mp h').2
    have hSum : ∑ k : Fin N, (1 - (u.1 k k).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← suNReTr_eq_sum_diag, h, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [hLe k]).mp hSum i (Finset.mem_univ i)
    linarith
  have hRow : ∀ i : Fin N, ∑ k : Fin N, ‖u.1 i k‖ ^ 2 = 1 := fun i => by
    have hu := congrArg Complex.re (congrFun (congrFun u.2.1.2 i) i)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hu
    rw [← hu]; exact Finset.sum_congr rfl fun k _ => by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  apply Subtype.ext; ext i j
  change u.1 i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j
  have hNormSq : ‖u.1 i i‖ ^ 2 = (u.1 i i).re ^ 2 + (u.1 i i).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hGe1 : 1 ≤ ‖u.1 i i‖ ^ 2 := by rw [hNormSq, hDiagRe i]; nlinarith [sq_nonneg (u.1 i i).im]
  have hRest : ∑ k ∈ Finset.univ.erase i, ‖u.1 i k‖ ^ 2 = 0 := by
    have hS := Finset.add_sum_erase Finset.univ (fun k => ‖u.1 i k‖ ^ 2) (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase i, ‖u.1 i k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hRow i]
  by_cases hij : i = j
  · subst hij; have hNorm1 : ‖u.1 i i‖ ^ 2 = 1 := by linarith [hRow i, Finset.add_sum_erase Finset.univ (fun k => ‖u.1 i k‖ ^ 2) (Finset.mem_univ i)]
    have him : (u.1 i i).im = 0 := by nlinarith [hNormSq, hDiagRe i, hNorm1]
    exact Complex.ext (by simp [hDiagRe i]) (by simp [him])
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hRest j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
    rw [Matrix.one_apply_ne hij]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **Exact Deep-Higgs Eigenvalue Limit (`∀ N ≥ 2`):** `fundEigenvalue N κ → 1` as `κ → ∞`. -/
theorem tendsto_fundEigenvalue_atTop {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun κ => fundEigenvalue N κ) Filter.atTop (nhds 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRep : ∀ κ : ℝ, fundEigenvalue N κ = (∫ u, (suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N)) / linkPartition N κ := fun κ => by
    have hSum : ∑ i : Fin N, ∫ u, u.1 i i ∂(tiltedLinkMeasure N κ) = (N : ℂ) * (fundEigenvalue N κ : ℂ) := by
      simp [integral_tiltedLink_entry hN κ]
    rw [← integral_finsetSum _ fun i _ => (continuous_suN_entry N i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)] at hSum
    have hRe := congrArg (RCLike.re (K := ℂ)) hSum
    rw [← integral_re (integrable_finsetSum _ fun i _ => (continuous_suN_entry N i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hRe
    simp only [RCLike.re_to_complex, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hRe
    have hEq : ∫ u, suNReTr N u ∂(tiltedLinkMeasure N κ) = (N : ℝ) * fundEigenvalue N κ := by
      simpa only [suNReTr_eq_sum_diag] using hRe
    rw [tiltedLinkMeasure, integral_densityLinkMeasure (continuous_linkWeight N κ) (fun u => (linkWeight_pos N κ u).le) (linkPartition_pos N κ)] at hEq
    have hDiv : (∫ u, (suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N)) / linkPartition N κ =
        (∫ u, (linkWeight N κ u / linkPartition N κ) * suNReTr N u ∂(suNHaarMeasure N)) / (N : ℝ) := by
      rw [← integral_div, ← integral_div]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    rw [hDiv, show (fun u => (linkWeight N κ u / linkPartition N κ) * suNReTr N u) = fun u => (linkWeight N κ u / linkPartition N κ) • suNReTr N u from rfl, hEq, mul_div_cancel_left₀ _ hNpos.ne']
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  let U_good : Set (CompactSU N) := {u | 1 - δ / 2 < suNReTr N u / (N : ℝ)}
  have hUopen : IsOpen U_good := isOpen_lt continuous_const ((suNReTr_continuous N).div_const _)
  have hUmem : (1 : CompactSU N) ∈ U_good := by simp only [U_good, Set.mem_ofPred_eq, suNReTr_one, div_self hNpos.ne']; linarith
  have hm0 : 0 < (suNHaarMeasure N U_good).toReal := ENNReal.toReal_pos (hUopen.measure_pos (suNHaarMeasure N) ⟨1, hUmem⟩).ne' (measure_ne_top _ _)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 / δ) * Real.log (4 / (δ * (suNHaarMeasure N U_good).toReal)))
  refine ⟨max 1 (K₀ : ℝ), fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := le_trans (le_max_left _ _) hκ; have hκpos : 0 < κ := by linarith
  have hbd := fundEigenvalue_bounds hN hκpos
  have hZlo : (suNHaarMeasure N U_good).toReal * Real.exp (κ * (1 - δ / 2)) ≤ linkPartition N κ := by
    have h1 : (suNHaarMeasure N U_good).toReal * Real.exp (κ * (1 - δ / 2)) = ∫ _u in U_good, Real.exp (κ * (1 - δ / 2)) ∂(suNHaarMeasure N) := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    rw [h1, linkPartition]
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) ((continuous_linkWeight N κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn hUopen.measurableSet fun u hu => ?_).trans
      (setIntegral_le_integral ((continuous_linkWeight N κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun u => (linkWeight_pos N κ u).le))
    rw [linkWeight]; exact Real.exp_le_exp.mpr (by rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_of_lt hu) hκpos.le)
  let A : Set (CompactSU N) := {u | 1 - δ ≤ suNReTr N u / (N : ℝ)}
  have hAmeas : MeasurableSet A := (isClosed_le continuous_const ((suNReTr_continuous N).div_const _)).measurableSet
  have hNum : ∫ u, (1 - suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N) ≤ δ * linkPartition N κ + 2 * Real.exp (κ * (1 - δ)) := by
    have hint : Integrable (fun u => (1 - suNReTr N u / (N : ℝ)) * linkWeight N κ u) (suNHaarMeasure N) :=
      ((continuous_const.sub ((suNReTr_continuous N).div_const _)).mul (continuous_linkWeight N κ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_add_compl hAmeas hint]
    have hOnA : ∫ u in A, (1 - suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N) ≤ δ * linkPartition N κ := by
      calc _ ≤ ∫ u in A, δ * linkWeight N κ u ∂(suNHaarMeasure N) := setIntegral_mono_on hint.integrableOn
              (((continuous_linkWeight N κ).const_mul δ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn hAmeas fun u hu =>
                mul_le_mul_of_nonneg_right (by simp only [A, Set.mem_ofPred_eq] at hu; linarith) (linkWeight_pos N κ u).le
        _ ≤ ∫ u, δ * linkWeight N κ u ∂(suNHaarMeasure N) := setIntegral_le_integral
              (((continuous_linkWeight N κ).const_mul δ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (Filter.Eventually.of_forall fun u => mul_nonneg hδ.le (linkWeight_pos N κ u).le)
        _ = δ * linkPartition N κ := by rw [integral_const_mul, linkPartition]
    have hOnAc : ∫ u in Aᶜ, (1 - suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N) ≤ 2 * Real.exp (κ * (1 - δ)) := by
      calc _ ≤ ∫ _u in Aᶜ, (2 * Real.exp (κ * (1 - δ))) ∂(suNHaarMeasure N) := setIntegral_mono_on hint.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hAmeas.compl fun u hu => by
                have htr : suNReTr N u / (N : ℝ) < 1 - δ := by simpa only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hu
                have hlb : -1 ≤ suNReTr N u / (N : ℝ) := by have := (abs_le.mp (abs_suNReTr_le N u)).1; rw [le_div_iff₀ hNpos]; linarith
                have hw : linkWeight N κ u ≤ Real.exp (κ * (1 - δ)) := by
                  rw [linkWeight]; exact Real.exp_le_exp.mpr (by rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htr.le hκpos.le)
                exact mul_le_mul (by linarith) hw (linkWeight_pos N κ u).le (by norm_num)
        _ ≤ ∫ _u, (2 * Real.exp (κ * (1 - δ))) ∂(suNHaarMeasure N) := setIntegral_le_integral (integrable_const _) (Filter.Eventually.of_forall fun _ => by positivity)
        _ = 2 * Real.exp (κ * (1 - δ)) := by simp
    linarith
  have hGap : 1 - fundEigenvalue N κ = (∫ u, (1 - suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N)) / linkPartition N κ := by
    rw [hRep κ, show 1 - (∫ u, (suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N)) / linkPartition N κ =
        (linkPartition N κ - ∫ u, (suNReTr N u / (N : ℝ)) * linkWeight N κ u ∂(suNHaarMeasure N)) / linkPartition N κ by field_simp [(linkPartition_pos N κ).ne']]
    have hint1 : Integrable (fun u => linkWeight N κ u) (suNHaarMeasure N) :=
      (continuous_linkWeight N κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u => suNReTr N u / (N : ℝ) * linkWeight N κ u) (suNHaarMeasure N) :=
      (((suNReTr_continuous N).div_const _).mul (continuous_linkWeight N κ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    congr 1; rw [linkPartition, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  have hTail : 2 * Real.exp (κ * (1 - δ)) / linkPartition N κ < δ := by
    have h1 : 2 * Real.exp (κ * (1 - δ)) / linkPartition N κ ≤ (2 / (suNHaarMeasure N U_good).toReal) * Real.exp (-(κ * δ / 2)) := by
      calc 2 * Real.exp (κ * (1 - δ)) / linkPartition N κ
          ≤ 2 * Real.exp (κ * (1 - δ)) / ((suNHaarMeasure N U_good).toReal * Real.exp (κ * (1 - δ / 2))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hZlo
        _ = (2 / (suNHaarMeasure N U_good).toReal) * Real.exp (-(κ * δ / 2)) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
    have hExpLt : Real.exp (-(κ * δ / 2)) < δ * (suNHaarMeasure N U_good).toReal / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div, ← Real.log_lt_iff_lt_exp (by positivity)]
      have hκK : (2 / δ) * Real.log (4 / (δ * (suNHaarMeasure N U_good).toReal)) < κ := lt_of_lt_of_le hK₀ (le_trans (le_max_right _ _) hκ)
      have hMul := mul_lt_mul_of_pos_left hκK (by positivity : 0 < δ / 2)
      have hSimp : (δ / 2) * ((2 / δ) * Real.log (4 / (δ * (suNHaarMeasure N U_good).toReal))) = Real.log (4 / (δ * (suNHaarMeasure N U_good).toReal)) := by field_simp [hδ.ne']
      linarith
    calc _ ≤ (2 / (suNHaarMeasure N U_good).toReal) * Real.exp (-(κ * δ / 2)) := h1
      _ < (2 / (suNHaarMeasure N U_good).toReal) * (δ * (suNHaarMeasure N U_good).toReal / 4) := mul_lt_mul_of_pos_left hExpLt (by positivity)
      _ = δ / 2 := by field_simp [hm0.ne']; ring
      _ < δ := by linarith
  have hGapLt : 1 - fundEigenvalue N κ < ε := by
    have hDiv := div_le_div_of_nonneg_right hNum (linkPartition_pos N κ).le
    rw [← hGap, add_div, mul_div_cancel_right₀ _ (linkPartition_pos N κ).ne'] at hDiv
    have hδle : δ ≤ ε / 2 := min_le_left _ _; linarith
  rw [Real.dist_eq, abs_of_neg (by linarith [lt_of_le_of_lt hbd.2.1 hbd.2.2])]; linarith

/-- **Exact Deep-Higgs Wilson-Loop Limit (`∀ N ≥ 2`, fixed `L, R, T, β`):**
`wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ → 1` as `κ → ∞`. -/
theorem tendsto_wilsonExpectGH4D_atTop {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ)
    (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) :
    Filter.Tendsto (fun κ => wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ) Filter.atTop (nhds 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : Config4D N L → ℂ := wilsonLoop4D N hR hT y₀ z₀
  have hfCont : Continuous f := by
    have hEq : f = fun U => ((1 : ℂ) / (N : ℂ)) * ∑ i : Fin N, orientedListProd U (rectLoopList4D hR hT y₀ z₀) i i :=
      funext fun U => by simp [f, wilsonLoop4D, rectLoopHol4D_eq_orientedListProd, Matrix.trace, Matrix.diag]
    rw [hEq]; exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_orientedListProd N _ i i)
  have hfOne : f (fun _ => 1) = 1 := by
    have hHol : rectLoopHol4D N hR hT y₀ z₀ (fun _ => 1) = 1 := by
      have hP : ∀ n : ℕ, prodPath (fun _ : Fin n => (1 : CompactSU N)) = 1 := fun n => by
        induction n with | zero => rfl | succ n ih => rw [prodPath_succ, ih, one_mul]
      simp [rectLoopHol4D, hP]
    simp only [f, wilsonLoop4D, hHol, OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin]; field_simp [hN0]
  have hfNorm : ∀ U, ‖f U‖ ≤ 1 := fun U => by
    rw [show f U = ((1 : ℂ) / (N : ℂ)) * (rectLoopHol4D N hR hT y₀ z₀ U).1.trace from rfl, norm_mul, one_div, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ hNpos, mul_one]
    exact (norm_sum_le _ _).trans (by
      calc ∑ i : Fin N, ‖(rectLoopHol4D N hR hT y₀ z₀ U).1 i i‖ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i
        _ = (N : ℝ) := by simp)
  let Slink : Config4D N L → ℝ := fun U => ∑ e : Link4D L, suNReTr N (U e) / (N : ℝ)
  have hScont : Continuous Slink := continuous_finsetSum _ fun e _ => ((suNReTr_continuous N).div_const _).comp (continuous_apply e)
  have hSmax : ∀ U, Slink U ≤ (Fintype.card (Link4D L) : ℝ) := fun U => by
    calc Slink U ≤ ∑ _e : Link4D L, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
          rw [div_le_one hNpos]; exact (abs_le.mp (abs_suNReTr_le N (U e))).2
      _ = (Fintype.card (Link4D L) : ℝ) := by simp
  have hProcaEq : ∀ κ U, procaLinkWeight4D N κ U = Real.exp (κ * Slink U) := fun κ U => by
    simp only [procaLinkWeight4D, linkWeight, ← Real.exp_sum, Slink, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  set Bmin : ℝ := Real.exp (-|β|) ^ Fintype.card (Plaq4D' L)
  set Bmax : ℝ := Real.exp (|β|) ^ Fintype.card (Plaq4D' L)
  have hBminP : 0 < Bmin := pow_pos (Real.exp_pos _) _
  have hBbounds : ∀ U, Bmin ≤ boltzmann4D N β U ∧ boltzmann4D N β U ≤ Bmax := fun U => by
    refine ⟨?_, ?_⟩
    · dsimp only [Bmin]; rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => (linkWeight_abs_bounds N β _).1
    · dsimp only [Bmax]; rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => (linkWeight_pos N β _).le) fun p _ => (linkWeight_abs_bounds N β _).2
  have hBPpos : ∀ (κ : ℝ) (U : Config4D N L), 0 < boltzmannProca4D N β κ U := fun κ U =>
    mul_pos (Finset.prod_pos fun _ _ => linkWeight_pos N β _) (Finset.prod_pos fun _ _ => linkWeight_pos N κ _)
  have hSub1 : ∀ κ : ℝ, wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ - 1 =
      (∫ U, (f U - 1) * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L)) / (partitionFnProca4D N L β κ : ℂ) := fun κ => by
    have hZ := (partitionFnProca4D_pos N L β κ).ne'
    unfold wilsonExpectProca4D expectProca4D; rw [div_sub_one (Complex.ofReal_ne_zero.mpr hZ)]; congr 1
    have hZeq : (partitionFnProca4D N L β κ : ℂ) = ∫ U, (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    have hintN : Integrable (fun U => wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannProca4D N β κ U : ℂ)) (μConfig4D N L) :=
      integrable_of_continuous_config4D (hfCont.mul (Complex.continuous_ofReal.comp (continuous_boltzmannProca4D N β κ)))
    have hintD : Integrable (fun U => (boltzmannProca4D N β κ U : ℂ)) (μConfig4D N L) :=
      integrable_of_continuous_config4D (Complex.continuous_ofReal.comp (continuous_boltzmannProca4D N β κ))
    rw [hZeq, ← integral_sub hintN hintD]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [f]; ring)
  rw [Metric.tendsto_atTop]; intro ε hε
  let V : Set (Config4D N L) := {U | ‖f U - 1‖ < ε / 2}
  have hVopen : IsOpen V := isOpen_lt ((hfCont.sub continuous_const).norm) continuous_const
  have hV1 : (fun _ : Link4D L => (1 : CompactSU N)) ∈ V := by simp only [V, Set.mem_ofPred_eq, hfOne, sub_self, norm_zero]; linarith
  by_cases hVcEmp : Vᶜ = ∅
  · refine ⟨0, fun κ _ => ?_⟩
    rw [(suN_gaugeHiggs_unitary_gauge N L β κ).2.2 R T hR hT y₀ z₀, dist_eq_norm, hSub1 κ, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (partitionFnProca4D_pos N L β κ), div_lt_iff₀ (partitionFnProca4D_pos N L β κ)]
    have hLe : ‖∫ U, (f U - 1) * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L)‖ ≤ (ε / 2) * partitionFnProca4D N L β κ := by
      have hintL : Integrable (fun U => ‖(f U - 1) * (boltzmannProca4D N β κ U : ℂ)‖) (μConfig4D N L) :=
        integrable_of_continuous_config4D (((hfCont.sub continuous_const).mul (Complex.continuous_ofReal.comp (continuous_boltzmannProca4D N β κ))).norm)
      have hintR : Integrable (fun U => (ε / 2) * boltzmannProca4D N β κ U) (μConfig4D N L) :=
        integrable_of_continuous_config4D ((continuous_boltzmannProca4D N β κ).const_mul (ε / 2))
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hintL hintR fun U => ?_).trans (by rw [integral_const_mul, partitionFnProca4D]))
      have hU : U ∈ V := by by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hVcEmp U h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hBPpos κ U)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hU) (hBPpos κ U).le
    nlinarith [partitionFnProca4D_pos N L β κ]
  · obtain ⟨U₀, hU₀, hMin⟩ := hVopen.isClosed_compl.isCompact.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hVcEmp)
      ((continuous_const (y := (Fintype.card (Link4D L) : ℝ))).sub hScont).continuousOn
    set δ : ℝ := (Fintype.card (Link4D L) : ℝ) - Slink U₀
    have hδ : 0 < δ := by
      have hne : U₀ ≠ fun _ => 1 := fun h => hU₀ (h ▸ hV1)
      refine lt_of_le_of_ne (by linarith [hSmax U₀]) fun hEq => hne (funext fun e => suN_eq_one_of_reTr_eq (U₀ e) ?_)
      have hSum0 : ∑ e' : Link4D L, (1 - suNReTr N (U₀ e') / (N : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; linarith
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => by
        have := (abs_le.mp (abs_suNReTr_le N (U₀ e'))).2; rw [sub_nonneg, div_le_one hNpos]; exact this).mp hSum0 e (Finset.mem_univ e)
      exact (div_eq_one_iff_eq hNpos.ne').mp (by linarith)
    set δ' : ℝ := δ / (2 * ((Fintype.card (Link4D L) : ℝ) + 1)); have hδ' : 0 < δ' := by positivity
    let U_sm : Set (CompactSU N) := {u | 1 - δ' < suNReTr N u / (N : ℝ)}
    have hUsmOpen : IsOpen U_sm := isOpen_lt continuous_const ((suNReTr_continuous N).div_const _)
    have hm1 : 0 < (suNHaarMeasure N U_sm).toReal := ENNReal.toReal_pos (hUsmOpen.measure_pos (suNHaarMeasure N) ⟨1, by simp [U_sm, suNReTr_one, div_self hNpos.ne', hδ']⟩).ne' (measure_ne_top _ _)
    let Wbox : Set (Config4D N L) := Set.univ.pi fun _ : Link4D L => U_sm
    have hWmeas : MeasurableSet Wbox := MeasurableSet.univ_pi fun _ => hUsmOpen.measurableSet
    have hmW : (μConfig4D N L Wbox).toReal = (suNHaarMeasure N U_sm).toReal ^ Fintype.card (Link4D L) := by
      rw [μConfig4D, Measure.pi_pi, ENNReal.toReal_prod]; simp
    have hmWpos : 0 < (μConfig4D N L Wbox).toReal := by rw [hmW]; exact pow_pos hm1 _
    set Cconst : ℝ := 2 * Bmax / ((μConfig4D N L Wbox).toReal * Bmin); have hCpos : 0 < Cconst := by positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 / δ) * Real.log (4 * Cconst / ε))
    refine ⟨max 1 (K₀ : ℝ), fun κ hκ => ?_⟩
    have hκpos : 0 < κ := by linarith [le_trans (le_max_left 1 (K₀ : ℝ)) hκ]
    rw [(suN_gaugeHiggs_unitary_gauge N L β κ).2.2 R T hR hT y₀ z₀, dist_eq_norm, hSub1 κ]
    have hZlo : (μConfig4D N L Wbox).toReal * Bmin * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ / 2)) ≤ partitionFnProca4D N L β κ := by
      have h1 : (μConfig4D N L Wbox).toReal * (Bmin * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ / 2))) =
          ∫ _U in Wbox, (Bmin * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ / 2))) ∂(μConfig4D N L) := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      rw [mul_assoc, h1, partitionFnProca4D]
      refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        (integrable_of_continuous_config4D (continuous_boltzmannProca4D N β κ)).integrableOn hWmeas fun U hU => ?_).trans
        (setIntegral_le_integral (integrable_of_continuous_config4D (continuous_boltzmannProca4D N β κ))
          (Filter.Eventually.of_forall fun U => mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos N β _).le) (Finset.prod_nonneg fun _ _ => (linkWeight_pos N κ _).le)))
      rw [boltzmannProca4D, hProcaEq]
      have hSge : (Fintype.card (Link4D L) : ℝ) - δ / 2 ≤ Slink U := by
        have hsum : ∑ _e : Link4D L, (1 - δ') ≤ Slink U := Finset.sum_le_sum fun e _ => le_of_lt (hU e (Set.mem_univ e))
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
        have hδle : (Fintype.card (Link4D L) : ℝ) * δ' ≤ δ / 2 := by
          simp only [δ']; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : (Fintype.card (Link4D L) : ℝ) ≤ (Fintype.card (Link4D L) : ℝ) + 1 := by linarith
          nlinarith
        linarith
      exact mul_le_mul (hBbounds U).1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSge hκpos.le)) (Real.exp_nonneg _) (hBminP.le.trans (hBbounds U).1)
    have hNumLe : ‖∫ U, (f U - 1) * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L)‖ ≤
        (ε / 2) * partitionFnProca4D N L β κ + 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) := by
      have hint : Integrable (fun U => ‖(f U - 1) * (boltzmannProca4D N β κ U : ℂ)‖) (μConfig4D N L) :=
        integrable_of_continuous_config4D (((hfCont.sub continuous_const).mul (Complex.continuous_ofReal.comp (continuous_boltzmannProca4D N β κ))).norm)
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_add_compl hVopen.measurableSet hint]
      have hOnV : ∫ U in V, ‖(f U - 1) * (boltzmannProca4D N β κ U : ℂ)‖ ∂(μConfig4D N L) ≤ (ε / 2) * partitionFnProca4D N L β κ := by
        have hintV : Integrable (fun U => (ε / 2) * boltzmannProca4D N β κ U) (μConfig4D N L) :=
          integrable_of_continuous_config4D ((continuous_boltzmannProca4D N β κ).const_mul (ε / 2))
        calc _ ≤ ∫ U in V, (ε / 2) * boltzmannProca4D N β κ U ∂(μConfig4D N L) := setIntegral_mono_on hint.integrableOn
                hintV.integrableOn
                hVopen.measurableSet fun U hU => by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hBPpos κ U)]
                  exact mul_le_mul_of_nonneg_right (le_of_lt hU) (hBPpos κ U).le
          _ ≤ ∫ U, (ε / 2) * boltzmannProca4D N β κ U ∂(μConfig4D N L) := setIntegral_le_integral hintV
                (Filter.Eventually.of_forall fun U => mul_nonneg (by positivity) (hBPpos κ U).le)
          _ = (ε / 2) * partitionFnProca4D N L β κ := by rw [integral_const_mul, partitionFnProca4D]
      have hOnVc : ∫ U in Vᶜ, ‖(f U - 1) * (boltzmannProca4D N β κ U : ℂ)‖ ∂(μConfig4D N L) ≤ 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) := by
        calc _ ≤ ∫ _U in Vᶜ, (2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ))) ∂(μConfig4D N L) := setIntegral_mono_on hint.integrableOn
                (integrableOn_const (hs := measure_ne_top _ _)) hVopen.measurableSet.compl fun U hU => by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hBPpos κ U), boltzmannProca4D, hProcaEq, mul_assoc]
                  have hf2 : ‖f U - 1‖ ≤ 2 := (norm_sub_le (f U) 1).trans (by rw [norm_one]; linarith [hfNorm U])
                  have hSle : Slink U ≤ (Fintype.card (Link4D L) : ℝ) - δ := by
                    have hle : (Fintype.card (Link4D L) : ℝ) - Slink U₀ ≤ (Fintype.card (Link4D L) : ℝ) - Slink U := hMin hU
                    dsimp only [δ]; linarith
                  exact mul_le_mul hf2 (mul_le_mul (hBbounds U).2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSle hκpos.le)) (Real.exp_nonneg _) (by positivity))
                    (mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos N β _).le) (Real.exp_nonneg _)) (by norm_num)
          _ ≤ ∫ _U, (2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ))) ∂(μConfig4D N L) :=
                setIntegral_le_integral (integrable_const _) (Filter.Eventually.of_forall fun _ => by positivity)
          _ = 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) := by simp
      linarith
    have hTail : 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) / partitionFnProca4D N L β κ < ε / 2 := by
      have h1 : 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) / partitionFnProca4D N L β κ ≤ Cconst * Real.exp (-(κ * δ / 2)) := by
        calc _ ≤ 2 * Bmax * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ)) / ((μConfig4D N L Wbox).toReal * Bmin * Real.exp (κ * ((Fintype.card (Link4D L) : ℝ) - δ / 2))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hZlo
          _ = Cconst * Real.exp (-(κ * δ / 2)) := by simp only [Cconst]; rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
      have hExpLt : Real.exp (-(κ * δ / 2)) < ε / (4 * Cconst) := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div, ← Real.log_lt_iff_lt_exp (by positivity)]
        have hκK : (2 / δ) * Real.log (4 * Cconst / ε) < κ := lt_of_lt_of_le hK₀ (le_trans (le_max_right _ _) hκ)
        have hMul := mul_lt_mul_of_pos_left hκK (by positivity : 0 < δ / 2)
        have hSimp : (δ / 2) * ((2 / δ) * Real.log (4 * Cconst / ε)) = Real.log (4 * Cconst / ε) := by field_simp [hδ.ne']
        linarith
      calc _ ≤ Cconst * Real.exp (-(κ * δ / 2)) := h1
        _ < Cconst * (ε / (4 * Cconst)) := mul_lt_mul_of_pos_left hExpLt hCpos
        _ = ε / 4 := by field_simp [hCpos.ne']
        _ < ε / 2 := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (partitionFnProca4D_pos N L β κ)]
    have hDiv := div_le_div_of_nonneg_right hNumLe (partitionFnProca4D_pos N L β κ).le
    rw [add_div, mul_div_cancel_right₀ _ (partitionFnProca4D_pos N L β κ).ne'] at hDiv; linarith

end DeepHiggsLimit

/-! ### 4. Concrete `SU(3)` Benchmark & All-`N ≥ 2` Fradkin–Shenker Master Theorem -/

section MasterTheorem

/-- **All-`N ≥ 2` 4D `SU(N)` Gauge–Higgs (Fradkin–Shenker) Master Theorem.** -/
theorem fradkin_shenker_4d_suN_gauge_higgs_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ (L : Fin 4 → ℕ) (β κ : ℝ), partitionFnGH4D N L β κ = partitionFnProca4D N L β κ ∧
      ∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ = wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ) ∧
    ((∀ (L : Fin 4 → ℕ) (β κ_adj : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L),
        boltzmannAdjGH4D N β κ_adj (hyperplaneCenterFlip4D N hN U) V = boltzmannAdjGH4D N β κ_adj U V) ∧
     (∀ (L : Fin 4 → ℕ) {β : ℝ} (κ_adj : ℝ), InStrongCouplingWindow β →
        ∀ (R T : ℕ) (_ : 1 ≤ R) (_ : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
          ‖wilsonExpectAdjGH4D N L R T hR hT y₀ z₀ β κ_adj‖ ≤ Real.exp (-suNCoupledStringTension β * (R * T : ℝ))) ∧
     (∀ (L : Fin 4 → ℕ), 0 < L 0 → ∀ (β κ : ℝ), κ ≠ 0 →
        boltzmannGH4D N β κ (hyperplaneCenterFlip4D (L := L) N hN (fun _ => 1)) (fun _ => 1) ≠
          boltzmannGH4D N β κ (fun _ : Link4D L => 1) (fun _ : Site4D L => 1))) ∧
    (∀ {κ : ℝ}, 0 < κ → ∃ β₀ : ℝ, 0 < β₀ ∧ InCoupledHiggsWindow N β₀ κ ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ((1 / 2) * fundEigenvalue N κ) ^ (2 * (R + T)) ≤ (wilsonExpectGH4D N L R T hR hT y₀ z₀ β₀ κ).re) ∧
      (∀ {C σ : ℝ}, 0 < C → 0 < σ → ∃ M : ℕ, 1 ≤ M ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), M ≤ R → M ≤ T →
        C * Real.exp (-σ * (R * T : ℝ)) < (wilsonExpectGH4D N L R T hR hT y₀ z₀ β₀ κ).re)) ∧
    ((∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (κ : ℝ),
        wilsonExpectGH4D N L R T hR hT y₀ z₀ 0 κ = ((fundEigenvalue N κ : ℝ) ^ (2 * (R + T)) : ℂ)) ∧
     Filter.Tendsto (fun κ => fundEigenvalue N κ) Filter.atTop (nhds 1) ∧
     (∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ),
        Filter.Tendsto (fun κ => wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ) Filter.atTop (nhds 1))) := by
  refine ⟨fun L β κ => ⟨(suN_gaugeHiggs_unitary_gauge N L β κ).1, (suN_gaugeHiggs_unitary_gauge N L β κ).2.2⟩,
    ⟨fun L β κ_adj U V => boltzmannAdjGH4D_hyperplaneCenter_invariant hN β κ_adj U V,
     fun L β κ_adj hβ R T hR1 hT1 hR hT y₀ z₀ => by simpa only [Nat.cast_mul] using wilsonExpectAdjGH4D_area_law_uniform hN hβ κ_adj L R T hR1 hT1 hR hT y₀ z₀,
     fun L h0 β κ hκ => boltzmannGH4D_hyperplaneCenter_breaks L hN h0 β hκ⟩, fun hκ => ?_,
    ⟨fun L R T hR1 hT1 hR hT y₀ z₀ κ => wilsonExpectGH4D_beta_zero hN L R T hR1 hT1 hR hT y₀ z₀ κ,
     tendsto_fundEigenvalue_atTop hN, fun L R T hR hT y₀ z₀ β => tendsto_wilsonExpectGH4D_atTop hN L R T hR hT y₀ z₀ β⟩⟩
  obtain ⟨β₀, hβ₀pos, hWin⟩ := coupledHiggsWindow_nonempty hN hκ
  exact ⟨β₀, hβ₀pos, hWin, fun L R T hR1 hT1 hR hT y₀ z₀ => suN_coupled_fundamental_higgs_perimeter_law hN L R T hR1 hT1 hR hT y₀ z₀ hWin,
    fun hC hσ => suN_coupled_fundamental_higgs_breaks_area_law hN hWin hC hσ⟩

/-- **Concrete 4D `SU(3)` (QCD-Group) Gauge–Higgs Benchmark.** -/
theorem su3_fradkin_shenker_gauge_higgs_benchmark :
    (∀ (L : Fin 4 → ℕ) {β : ℝ} (κ_adj : ℝ), InStrongCouplingWindow β →
      ∀ (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpectAdjGH4D 3 L R T hR hT y₀ z₀ β κ_adj‖ ≤ Real.exp (-suNCoupledStringTension β * (R * T : ℝ))) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ((1 / 2) * fundEigenvalue 3 1) ^ (2 * (R + T)) ≤ (wilsonExpectGH4D 3 L R T hR hT y₀ z₀ β₀ 1).re) ∧
      (∀ {C σ : ℝ}, 0 < C → 0 < σ → ∃ M : ℕ, 1 ≤ M ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), M ≤ R → M ≤ T →
        C * Real.exp (-σ * (R * T : ℝ)) < (wilsonExpectGH4D 3 L R T hR hT y₀ z₀ β₀ 1).re)) ∧
    Filter.Tendsto (fun κ => fundEigenvalue 3 κ) Filter.atTop (nhds 1) := by
  have h3 := fradkin_shenker_4d_suN_gauge_higgs_master (N := 3) (by omega)
  obtain ⟨β₀, hβ₀, _, hPerim, hBrk⟩ := h3.2.2.1 (κ := 1) zero_lt_one
  exact ⟨fun L β κ_adj hβ R T hR1 hT1 hR hT y₀ z₀ => h3.2.1.2.1 L κ_adj hβ R T hR1 hT1 hR hT y₀ z₀, ⟨β₀, hβ₀, hPerim, hBrk⟩, h3.2.2.2.2.1⟩

end MasterTheorem
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
