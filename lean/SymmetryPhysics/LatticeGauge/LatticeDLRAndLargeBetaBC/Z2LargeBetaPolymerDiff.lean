/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.Z2SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2GeneralLengthBound

/-!
# Large-`β` `ℤ₂` Cocycle Polymer Comparison & Cold-`+1` vs Free Boundary-Condition Decay

Provides the low-temperature polymer comparison engine, uniform two-weight Kotecký–Preiss decay,
and 4D plaquette-cluster box-distance geometry for 4D pure `ℤ₂` Wilson lattice gauge theory
throughout the explicit deconfined window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`:

1. `polymerZR_wilson_ratio_diff_le`: abstract real-activity polymer-ratio metric comparison
   bounding `|Z₁(B) / Z₂(B) - Z₁(A) / Z₂(A)| ≤ 6 * C_S * exp (4 * C_S) * exp (-d)` for ANY
   `A ⊆ B` under `KoteckyPreissDecayCond` whenever `z₁ = z₂` outside `S` and `|z₁| = |z₂|`.
2. `koteckyPreissDecayCond_lowTemp` & `sum_odd_lowTemp_exp3_le`: uniform two-weight Kotecký–Preiss
   decay (`a γ = |γ|`, `b γ = 2 * |γ|`) for 4D low-temperature 3-cube cocycle polymers in
   `2^34 * exp (-2 * β) < 1`.
3. `plaqDistZ4`, `plaqBoxMarginZ4`, `clusterBoxDist`, `cubeConnected_coord_dist_le_pred`, and
   `clusterBoxDist_tri`: `ℓ^∞` box-boundary distance geometry and triangle inequality under
   `incompatCube` for 3-cube-connected plaquette clusters.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 PlaqZ4 embedSite4D polymerRatio_diff_le_metric)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

/-! ### 1. Abstract Polymer-Ratio Metric Comparison Lemma -/

section PolymerDiff

variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

private lemma exp_sub_one_le_mul_exp' (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u :=
  exp_sub_one_le_mul_exp_real u

/-- **Abstract Wilson-Loop Polymer-Ratio Metric Comparison Theorem:**
Suppose `A ⊆ B` and `S ⊆ B` are finite polymer sets, `z₁, z₂ : P → ℝ` satisfy `|z₁ γ| = |z₂ γ|`
on `B` and `z₁ γ = z₂ γ` on `B \ S`, and `z₂` satisfies `KoteckyPreissDecayCond` on `B` with
margin `a γ + size γ ≤ b γ`, `dist γ = 0` on `B \ A`, triangle inequality under `incompat`, and
`d ≤ dist γ + size γ` (with `size γ ≤ a γ`) for every `γ ∈ S`. Then
`|polymerZR z₁ B / polymerZR z₂ B - polymerZR z₁ A / polymerZR z₂ A| ≤
  6 * C_S * exp (4 * C_S) * exp (-d)` where `C_S ≥ ∑ γ ∈ S, |z₂ γ| * exp (3 * a γ)`. -/
theorem polymerZR_wilson_ratio_diff_le
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z₁ z₂ : P → ℝ} {a b : P → ℝ} {size dist : P → ℕ}
    {A B S : Finset P} (hAB : A ⊆ B) (hSB : S ⊆ B)
    (hAgree : ∀ γ ∈ B \ S, z₁ γ = z₂ γ) (hAbs : ∀ γ ∈ B, |z₁ γ| = |z₂ γ|)
    (hDecay : KoteckyPreissDecayCond incompat (fun γ => (z₂ γ : ℂ)) a b B)
    (hSize : ∀ γ ∈ B, 1 ≤ size γ) (hMargin : ∀ γ ∈ B, a γ + (size γ : ℝ) ≤ b γ)
    (hZero : ∀ γ ∈ B \ A, dist γ = 0)
    (hTri : ∀ γ ∈ B, ∀ γ' ∈ B, incompat γ γ' → dist γ ≤ dist γ' + size γ')
    {d : ℕ} {C_S : ℝ} (hCS0 : 0 ≤ C_S)
    (hDistS : ∀ γ ∈ S, d ≤ dist γ + size γ) (hAsize : ∀ γ ∈ S, (size γ : ℝ) ≤ a γ)
    (hSumS : ∑ γ ∈ S, |z₂ γ| * Real.exp (3 * a γ) ≤ C_S) :
    |polymerZR incompat z₁ B / polymerZR incompat z₂ B -
      polymerZR incompat z₁ A / polymerZR incompat z₂ A| ≤
      6 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) := by
  classical
  set S_A : Finset P := S ∩ A
  set S_E : Finset P := S \ A
  have hSAA : S_A ⊆ A := Finset.inter_subset_right
  have hSAS : S_A ⊆ S := Finset.inter_subset_left
  have hSES : S_E ⊆ S := Finset.sdiff_subset
  have hDisj : Disjoint S_A S_E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hSAA h1)
  have hUnion : S_A ∪ S_E = S := by
    ext γ; simp only [S_A, S_E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => h.elim And.left And.left, fun hS => if hA : γ ∈ A then Or.inl ⟨hS, hA⟩ else Or.inr ⟨hS, hA⟩⟩
  have hSum1 : ∑ γ ∈ S, |z₂ γ| * Real.exp (a γ) ≤ C_S :=
    (Finset.sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [hDecay.1 γ (hSB hγ)])) (abs_nonneg _)).trans hSumS
  have hSumSA1 : ∑ γ ∈ S_A, |z₂ γ| * Real.exp (a γ) ≤ C_S :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSAS fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)).trans hSum1
  -- Core step for any activity `z` with `|z| = |z₂|` on `B`
  have hStep : ∀ (z : P → ℝ), (∀ γ ∈ B, |z γ| = |z₂ γ|) →
      let RB := polymerZR incompat z (B \ S) / polymerZR incompat z B
      let RA := polymerZR incompat z (A \ S_A) / polymerZR incompat z A
      |RB - RA| ≤ 3 * C_S * Real.exp C_S * Real.exp (-(d : ℝ)) ∧
      Real.exp (-C_S) ≤ RB ∧ RB ≤ Real.exp C_S ∧
      Real.exp (-C_S) ≤ RA ∧ RA ≤ Real.exp C_S := fun z hzAbs => by
    intro RB RA
    have hDecZ : KoteckyPreissDecayCond incompat (fun γ => (z γ : ℂ)) a b B :=
      ⟨hDecay.1, hDecay.2.1, fun γ hγ => by
        have hEq : ∑ γ' ∈ closedNbhd incompat B γ, ‖(z γ' : ℂ)‖ * Real.exp (a γ' + b γ') =
            ∑ γ' ∈ closedNbhd incompat B γ, ‖(z₂ γ' : ℂ)‖ * Real.exp (a γ' + b γ') :=
          Finset.sum_congr rfl fun γ' hγ' => by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              hzAbs γ' (closedNbhd_subset B γ hγ')]
        rw [hEq]; exact hDecay.2.2 γ hγ⟩
    have hKP := hDecZ.toKoteckyPreissCond
    have hSumEqS : ∀ T ⊆ S, ∑ γ ∈ T, |z γ| * Real.exp (a γ) = ∑ γ ∈ T, |z₂ γ| * Real.exp (a γ) :=
      fun T hTS => Finset.sum_congr rfl fun γ hγ => by rw [hzAbs γ (hSB (hTS hγ))]
    have hBndB := polymerZR_sdiff_ratio_bounds hRefl hSymm hKP hSB
    have hBndA := polymerZR_sdiff_ratio_bounds hRefl hSymm (hKP.mono hAB) hSAA
    rw [hSumEqS S Finset.Subset.rfl] at hBndB
    rw [hSumEqS S_A hSAS] at hBndA
    have hRBLo : Real.exp (-C_S) ≤ RB := (Real.exp_le_exp.mpr (by linarith)).trans hBndB.1
    have hRBHi : RB ≤ Real.exp C_S := hBndB.2.trans (Real.exp_le_exp.mpr hSum1)
    have hRALo : Real.exp (-C_S) ≤ RA := (Real.exp_le_exp.mpr (by linarith)).trans hBndA.1
    have hRAHi : RA ≤ Real.exp C_S := hBndA.2.trans (Real.exp_le_exp.mpr hSumSA1)
    -- Term 1: deleting `S_E` from `B \ S_A`
    have hP1 : |RB - polymerZR incompat z (B \ S_A) / polymerZR incompat z B| ≤
        C_S * Real.exp C_S * Real.exp (-(d : ℝ)) := by
      have hEqS : B \ S = (B \ S_A) \ S_E := by
        rw [← hUnion]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      have hEsub : S_E ⊆ B \ S_A := fun γ hγ =>
        Finset.mem_sdiff.mpr ⟨hSB (hSES hγ), fun h => (Finset.mem_sdiff.mp hγ).2 (hSAA h)⟩
      have hPosBSA := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP (B \ S_A) Finset.sdiff_subset).1
      have hPosB := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP B Finset.Subset.rfl).1
      have hFac : RB - polymerZR incompat z (B \ S_A) / polymerZR incompat z B =
          (polymerZR incompat z (B \ S_A) / polymerZR incompat z B) *
            (polymerZR incompat z ((B \ S_A) \ S_E) / polymerZR incompat z (B \ S_A) - 1) := by
        dsimp only [RB]; rw [hEqS]; field_simp [hPosBSA.ne', hPosB.ne']
      rw [hFac, abs_mul]
      have hR1 : |polymerZR incompat z (B \ S_A) / polymerZR incompat z B| ≤
          Real.exp (∑ γ ∈ S_A, |z₂ γ| * Real.exp (a γ)) := by
        have h1 := polymerZR_sdiff_ratio_bounds hRefl hSymm hKP (hSAS.trans hSB)
        rw [hSumEqS S_A hSAS] at h1
        rw [abs_of_nonneg (div_nonneg hPosBSA.le hPosB.le)]; exact h1.2
      have hR2 : |polymerZR incompat z ((B \ S_A) \ S_E) / polymerZR incompat z (B \ S_A) - 1| ≤
          (∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ)) * Real.exp (∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ)) := by
        have hC := polymerZ_sdiff_ratio_sub_one_le hRefl hSymm (hKP.mono Finset.sdiff_subset) hEsub
        rw [← polymerZR_ofReal, ← polymerZR_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC
        have hEqSE : ∑ γ ∈ S_E, ‖(z γ : ℂ)‖ * Real.exp (a γ) = ∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ) :=
          Finset.sum_congr rfl fun γ hγ => by rw [Complex.norm_real, Real.norm_eq_abs, hzAbs γ (hSB (hSES hγ))]
        rw [hEqSE] at hC
        exact hC.trans (exp_sub_one_le_mul_exp' _)
      have hSumSE : ∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ) ≤ C_S * Real.exp (-(d : ℝ)) := by
        calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ S_E, |z₂ γ| * Real.exp (3 * a γ) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
              have hγS := hSES hγ
              have hD0 : dist γ = 0 := hZero γ (Finset.mem_sdiff.mpr ⟨hSB hγS, (Finset.mem_sdiff.mp hγ).2⟩)
              have hDist := hDistS γ hγS; rw [hD0, zero_add] at hDist
              have hDR : (d : ℝ) ≤ a γ := (by exact_mod_cast hDist : (d : ℝ) ≤ (size γ : ℝ)).trans (hAsize γ hγS)
              have hExpLe : Real.exp (a γ) ≤ Real.exp (-(d : ℝ)) * Real.exp (3 * a γ) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hDecay.1 γ (hSB hγS)])
              exact (mul_le_mul_of_nonneg_left hExpLe (abs_nonneg _)).trans_eq (by ring)
          _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ S, |z₂ γ| * Real.exp (3 * a γ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSES
                fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ ≤ C_S * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
      have hExpComb : Real.exp (∑ γ ∈ S_A, |z₂ γ| * Real.exp (a γ)) *
          Real.exp (∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ)) ≤ Real.exp C_S := by
        rw [← Real.exp_add, ← Finset.sum_union hDisj, hUnion]; exact Real.exp_le_exp.mpr hSum1
      have hProd := mul_le_mul hR1 hR2 (abs_nonneg _) (Real.exp_nonneg _)
      calc _ ≤ (∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ)) *
            (Real.exp (∑ γ ∈ S_A, |z₂ γ| * Real.exp (a γ)) * Real.exp (∑ γ ∈ S_E, |z₂ γ| * Real.exp (a γ))) := by
            linarith [hProd]
        _ ≤ (C_S * Real.exp (-(d : ℝ))) * Real.exp C_S :=
            mul_le_mul hSumSE hExpComb (by positivity) (by positivity)
        _ = C_S * Real.exp C_S * Real.exp (-(d : ℝ)) := by ring
    -- Term 2: `polymerRatio_diff_le_metric` on `A ⊆ B`, `S_A ⊆ A`, `δ = 1`
    have hP2 : |polymerZR incompat z (B \ S_A) / polymerZR incompat z B - RA| ≤
        2 * C_S * Real.exp C_S * Real.exp (-(d : ℝ)) := by
      have hMet := polymerRatio_diff_le_metric hRefl hSymm (z := fun γ => (z γ : ℂ))
        (a := a) (b := b) (size := size) (dist := dist) (δ := 1) (by norm_num)
        hAB hSAA hDecZ hSize (fun γ hγ => by simpa using hMargin γ hγ) hZero hTri
      rw [← polymerZR_ofReal, ← polymerZR_ofReal, ← polymerZR_ofReal, ← polymerZR_ofReal,
        ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hMet
      have hNormSA : ∀ γ ∈ S_A, ‖(z γ : ℂ)‖ = |z₂ γ| := fun γ hγ => by
        rw [Complex.norm_real, Real.norm_eq_abs, hzAbs γ (hSB (hSAS hγ))]
      have hSumW : ∑ γ ∈ S_A, ‖(z γ : ℂ)‖ * Real.exp (a γ) * (1 + a γ) * Real.exp (-1 * (dist γ : ℝ)) ≤
          C_S * Real.exp (-(d : ℝ)) := by
        calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ S_A, |z₂ γ| * Real.exp (3 * a γ) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
              rw [hNormSA γ hγ]
              have hγS := hSAS hγ
              have hDR : (d : ℝ) ≤ (dist γ : ℝ) + a γ :=
                (by exact_mod_cast hDistS γ hγS : (d : ℝ) ≤ (dist γ : ℝ) + (size γ : ℝ)).trans (by linarith [hAsize γ hγS])
              have h1 : (1 + a γ) * Real.exp (-1 * (dist γ : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (2 * a γ) := by
                have hle : a γ + -1 * (dist γ : ℝ) ≤ -(d : ℝ) + 2 * a γ := by linarith
                exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a γ)])
                  (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans
                  (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
              calc _ = (|z₂ γ| * Real.exp (a γ)) * ((1 + a γ) * Real.exp (-1 * (dist γ : ℝ))) := by ring
                _ ≤ (|z₂ γ| * Real.exp (a γ)) * (Real.exp (-(d : ℝ)) * Real.exp (2 * a γ)) :=
                    mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
                _ = Real.exp (-(d : ℝ)) * (|z₂ γ| * Real.exp (3 * a γ)) := by
                    rw [show Real.exp (3 * a γ) = Real.exp (a γ) * Real.exp (2 * a γ) by rw [← Real.exp_add]; congr 1; ring]; ring
          _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ S, |z₂ γ| * Real.exp (3 * a γ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSAS
                fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ ≤ C_S * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
      have hExpSA : Real.exp (∑ γ ∈ S_A, ‖(z γ : ℂ)‖ * Real.exp (a γ)) ≤ Real.exp C_S := by
        refine Real.exp_le_exp.mpr ?_
        calc ∑ γ ∈ S_A, ‖(z γ : ℂ)‖ * Real.exp (a γ) = ∑ γ ∈ S_A, |z₂ γ| * Real.exp (a γ) :=
              Finset.sum_congr rfl fun γ hγ => by rw [hNormSA γ hγ]
          _ ≤ C_S := hSumSA1
      exact hMet.trans (by
        calc _ ≤ 2 * (C_S * Real.exp (-(d : ℝ))) * Real.exp C_S :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpSA (Real.exp_nonneg _) (by positivity)
          _ = 2 * C_S * Real.exp C_S * Real.exp (-(d : ℝ)) := by ring)
    have hTriR := abs_sub_le RB (polymerZR incompat z (B \ S_A) / polymerZR incompat z B) RA
    exact ⟨by linarith, hRBLo, hRBHi, hRALo, hRAHi⟩
  obtain ⟨hD1, h1BLo, _, h1ALo, _⟩ := hStep z₁ hAbs
  obtain ⟨hD2, _, h2BHi, _, _⟩ := hStep z₂ (fun _ _ => rfl)
  set R1B := polymerZR incompat z₁ (B \ S) / polymerZR incompat z₁ B
  set R1A := polymerZR incompat z₁ (A \ S_A) / polymerZR incompat z₁ A
  set R2B := polymerZR incompat z₂ (B \ S) / polymerZR incompat z₂ B
  set R2A := polymerZR incompat z₂ (A \ S_A) / polymerZR incompat z₂ A
  have hSameB : polymerZR incompat z₁ (B \ S) = polymerZR incompat z₂ (B \ S) :=
    Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ =>
      hAgree γ (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)
  have hSameA : polymerZR incompat z₁ (A \ S_A) = polymerZR incompat z₂ (A \ S_A) :=
    Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ => by
      have hMem := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ
      exact hAgree γ (Finset.mem_sdiff.mpr ⟨hAB (Finset.mem_sdiff.mp hMem).1,
        fun hS => (Finset.mem_sdiff.mp hMem).2 (Finset.mem_inter.mpr ⟨hS, (Finset.mem_sdiff.mp hMem).1⟩)⟩)
  have h1Bpos : 0 < R1B := lt_of_lt_of_le (Real.exp_pos _) h1BLo
  have h1Apos : 0 < R1A := lt_of_lt_of_le (Real.exp_pos _) h1ALo
  have hKP2 := hDecay.toKoteckyPreissCond
  have hZ1B := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP2 (B \ S) Finset.sdiff_subset).1
  have hZ2B := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP2 B Finset.Subset.rfl).1
  have hZ1A := (polymerZR_pos_and_erase_bounds hRefl hSymm (hKP2.mono hAB) (A \ S_A) Finset.sdiff_subset).1
  have hZ2A := (polymerZR_pos_and_erase_bounds hRefl hSymm (hKP2.mono hAB) A Finset.Subset.rfl).1
  have hEqB : polymerZR incompat z₁ B / polymerZR incompat z₂ B = R2B / R1B := by
    dsimp only [R2B, R1B]; rw [hSameB]; field_simp [hZ1B.ne', hZ2B.ne']
  have hEqA : polymerZR incompat z₁ A / polymerZR incompat z₂ A = R2A / R1A := by
    dsimp only [R2A, R1A]; rw [hSameA]; field_simp [hZ1A.ne', hZ2A.ne']
  rw [hEqB, hEqA]
  have hSplit : R2B / R1B - R2A / R1A = (R2B - R2A) / R1A + R2B * (R1A - R1B) / (R1B * R1A) := by
    field_simp [h1Bpos.ne', h1Apos.ne']; ring
  rw [hSplit]
  have hT1 : |(R2B - R2A) / R1A| ≤ 3 * C_S * Real.exp (2 * C_S) * Real.exp (-(d : ℝ)) := by
    rw [abs_div, abs_of_pos h1Apos]
    calc |R2B - R2A| / R1A ≤ (3 * C_S * Real.exp C_S * Real.exp (-(d : ℝ))) / Real.exp (-C_S) :=
          div_le_div₀ (by positivity) hD2 (Real.exp_pos _) h1ALo
      _ = 3 * C_S * (Real.exp C_S * Real.exp C_S) * Real.exp (-(d : ℝ)) := by
          rw [Real.exp_neg C_S, div_inv_eq_mul]; ring
      _ = 3 * C_S * Real.exp (2 * C_S) * Real.exp (-(d : ℝ)) := by rw [← Real.exp_add, two_mul]
  have hT2 : |R2B * (R1A - R1B) / (R1B * R1A)| ≤ 3 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) := by
    have hR2Bnn : 0 ≤ R2B := div_nonneg hZ1B.le hZ2B.le
    rw [abs_div, abs_mul, abs_of_nonneg hR2Bnn, abs_of_pos (mul_pos h1Bpos h1Apos), abs_sub_comm]
    calc R2B * |R1B - R1A| / (R1B * R1A)
        ≤ (Real.exp C_S * (3 * C_S * Real.exp C_S * Real.exp (-(d : ℝ)))) / (Real.exp (-C_S) * Real.exp (-C_S)) :=
          div_le_div₀ (by positivity) (mul_le_mul h2BHi hD1 (abs_nonneg _) (Real.exp_nonneg _))
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (mul_le_mul h1BLo h1ALo (Real.exp_nonneg _) h1Bpos.le)
      _ = 3 * C_S * (Real.exp C_S * Real.exp C_S * Real.exp C_S * Real.exp C_S) * Real.exp (-(d : ℝ)) := by
          rw [← Real.exp_add, show -C_S + -C_S = -(2 * C_S) by ring, Real.exp_neg (2 * C_S),
              div_inv_eq_mul, show (2 : ℝ) * C_S = C_S + C_S by ring, Real.exp_add]; ring
      _ = 3 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
              show C_S + C_S + C_S + C_S = 4 * C_S by ring]
  have hExp24 : Real.exp (2 * C_S) ≤ Real.exp (4 * C_S) := Real.exp_le_exp.mpr (by linarith)
  calc |(R2B - R2A) / R1A + R2B * (R1A - R1B) / (R1B * R1A)|
      ≤ |(R2B - R2A) / R1A| + |R2B * (R1A - R1B) / (R1B * R1A)| := abs_add_le _ _
    _ ≤ 3 * C_S * Real.exp (2 * C_S) * Real.exp (-(d : ℝ)) + 3 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) :=
        add_le_add hT1 hT2
    _ ≤ 6 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) := by
        have : 3 * C_S * Real.exp (2 * C_S) * Real.exp (-(d : ℝ)) ≤
            3 * C_S * Real.exp (4 * C_S) * Real.exp (-(d : ℝ)) := by gcongr
        linarith

end PolymerDiff

/-! ### 2. Low-Temperature Two-Weight Kotecký–Preiss Decay & Odd-Polymer Bound -/

lemma geom_sum_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M N : ℕ) :
    ∑ m ∈ Finset.Icc M N, q ^ m ≤ q ^ M / (1 - q) := by
  by_cases hMN : M ≤ N
  · have hImg : Finset.Icc M N = (Finset.range (N - M + 1)).image (fun k => M + k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨m - M, by omega, by omega⟩, fun ⟨k, hk, hEq⟩ => by omega⟩
    rw [hImg, Finset.sum_image (fun a _ b _ h => by omega)]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hq1)]
    have h1q : 0 < 1 - q := by linarith
    have hRewrite : (q ^ (N - M + 1) - 1) / (q - 1) = (1 - q ^ (N - M + 1)) / (1 - q) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hRewrite, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hq0 M) (by linarith [pow_nonneg hq0 (N - M + 1)])) h1q.le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 M) (by linarith)

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hU : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) => hf b]
    linarith

/-- Uniform two-weight Kotecký–Preiss decay (`a γ = |γ|`, `b γ = 2 * |γ|`) for 4D low-temperature
cocycle polymers throughout `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`. -/
theorem koteckyPreissDecayCond_lowTemp (lo : SiteZ4) (L : Fin 4 → ℕ) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {zR : CubeClusterZ4 → ℝ} (hAbs : ∀ γ, |zR γ| = lowTempActivity β γ) :
    KoteckyPreissDecayCond incompatCube (fun γ => (zR γ : ℂ))
      aLow (fun γ => 2 * aLow γ) (cocyclePolymers lo L) := by
  classical
  set eβ := Real.exp (-2 * β)
  set q3 := (2 : ℝ) ^ 20 * Real.exp 3 * eβ
  have heβ : 0 < eβ := Real.exp_pos _
  have hq3_nn : 0 ≤ q3 := by positivity
  have he3 : Real.exp 3 < 32 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < 32 := by norm_num
  have hq3Small : q3 < 1 / 512 := by
    have h1 : q3 < (2 : ℝ) ^ 25 * eβ := by
      calc q3 = (2 : ℝ) ^ 20 * Real.exp 3 * eβ := rfl
        _ < (2 : ℝ) ^ 20 * 32 * eβ := by nlinarith
        _ = (2 : ℝ) ^ 25 * eβ := by norm_num
    nlinarith [show (2 : ℝ) ^ 34 = 512 * (2 : ℝ) ^ 25 by norm_num]
  have hTouch : ∀ p₀ : PlaqZ4,
      ∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (3 * aLow γ) ≤ 1 := fun p₀ => by
    set N := (shiftedBoxPlaqs lo L).card
    have hGroup : (∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (3 * aLow γ)) =
        ∑ m ∈ Finset.Icc 1 N, (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
          (Real.exp 3 * eβ) ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hTerm : ∀ γ ∈ (plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m),
            lowTempActivity β γ * Real.exp (3 * aLow γ) = (Real.exp 3 * eβ) ^ m := fun γ hγ => by
          rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
            mul_comm (Real.exp 3 ^ m), ← Real.exp_nat_mul 3 m, mul_comm (m : ℝ) 3]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
      · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
          Finset.card_le_card (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1⟩
    rw [hGroup]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, 42 * q3 ^ m := Finset.sum_le_sum fun m _ => by
          have hC : (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤
              42 * ((2 : ℝ) ^ 20) ^ m := by
            exact_mod_cast card_plaqCubeTouching_of_card_le (lo := lo) (L := L) p₀ m
          calc _ ≤ (42 * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 3 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
            _ = 42 * q3 ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q3]; ring
      _ = 42 * ∑ m ∈ Finset.Icc 1 N, q3 ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * (q3 ^ 1 / (1 - q3)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq3_nn (by linarith) 1 N) (by norm_num)
      _ ≤ 1 := by rw [pow_one, ← mul_div_assoc, div_le_one (by linarith : 0 < 1 - q3)]; linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ _ => ?_⟩
  have hSub : closedNbhd incompatCube (cocyclePolymers lo L) γ ⊆
      γ.plaqs.biUnion fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀ := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, q, hq, hSh⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, q, hq, hSh⟩⟩
  have hNorm : ∀ γ', ‖(zR γ' : ℂ)‖ * Real.exp (aLow γ' + 2 * aLow γ') =
      lowTempActivity β γ' * Real.exp (3 * aLow γ') := fun γ' => by
    rw [Complex.norm_real, Real.norm_eq_abs, hAbs, show aLow γ' + 2 * aLow γ' = 3 * aLow γ' by ring]
  simp_rw [hNorm]
  calc _ ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀),
            lowTempActivity β γ' * Real.exp (3 * aLow γ') :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqCubeTouching (cocyclePolymers lo L) p₀,
          lowTempActivity β γ' * Real.exp (3 * aLow γ') :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => hTouch p₀
    _ = aLow γ := by simp [aLow]

/-- Every odd-intersection cocycle polymer set `S` against `S₀` satisfies
`∑ γ ∈ S, lowTempActivity β γ * exp (3 * aLow γ) ≤ S₀.card` in `2^34 * exp (-2 * β) < 1`. -/
lemma sum_odd_lowTemp_exp3_le (lo : SiteZ4) (L : Fin 4 → ℕ) (S₀ : Finset PlaqZ4) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    ∑ γ ∈ (cocyclePolymers lo L).filter (fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1),
      lowTempActivity β γ * Real.exp (3 * aLow γ) ≤ (S₀.card : ℝ) := by
  classical
  have hDec := koteckyPreissDecayCond_lowTemp lo L hLarge (abs_lowTempActivity β)
  set S := (cocyclePolymers lo L).filter (fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1)
  have hSub : S ⊆ S₀.biUnion fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀ := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hΛ, hOdd⟩
    have hNe : (γ.plaqs ∩ S₀).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
    rcases hNe with ⟨p₀, hp₀⟩; rcases Finset.mem_inter.mp hp₀ with ⟨hpγ, hpS⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hpS, Finset.mem_filter.mpr ⟨hΛ, p₀, hpγ, sharesCubeZ4_refl p₀⟩⟩
  have hTouch : ∀ p₀ : PlaqZ4,
      ∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (3 * aLow γ) ≤ 1 := fun p₀ => by
    let single : CubeClusterZ4 := ⟨{p₀}, Finset.singleton_nonempty p₀, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
    have hSub2 : plaqCubeTouching (cocyclePolymers lo L) p₀ ⊆
        closedNbhd incompatCube (cocyclePolymers lo L) single := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hΛ, q, hq, hSh⟩
      exact Finset.mem_filter.mpr ⟨hΛ, p₀, Finset.mem_singleton_self p₀, q, hq, hSh⟩
    -- Directly apply the same bound as in `koteckyPreissDecayCond_lowTemp` via `hDec` if `single ∈ Λ`, or directly:
    set eβ := Real.exp (-2 * β); set q3 := (2 : ℝ) ^ 20 * Real.exp 3 * eβ
    have he3 : Real.exp 3 < 32 := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        _ < 32 := by norm_num
    have hq3Small : q3 < 1 / 512 := by
      have h1 : q3 < (2 : ℝ) ^ 25 * eβ := by
        calc q3 = (2 : ℝ) ^ 20 * Real.exp 3 * eβ := rfl
          _ < (2 : ℝ) ^ 20 * 32 * eβ := by nlinarith [Real.exp_pos (-2 * β)]
          _ = (2 : ℝ) ^ 25 * eβ := by norm_num
      nlinarith [show (2 : ℝ) ^ 34 = 512 * (2 : ℝ) ^ 25 by norm_num]
    set N := (shiftedBoxPlaqs lo L).card
    have hGroup : (∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (3 * aLow γ)) =
        ∑ m ∈ Finset.Icc 1 N, (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
          (Real.exp 3 * eβ) ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hTerm : ∀ γ ∈ (plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m),
            lowTempActivity β γ * Real.exp (3 * aLow γ) = (Real.exp 3 * eβ) ^ m := fun γ hγ => by
          rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
            mul_comm (Real.exp 3 ^ m), ← Real.exp_nat_mul 3 m, mul_comm (m : ℝ) 3]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
      · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
          Finset.card_le_card (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1⟩
    rw [hGroup]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, 42 * q3 ^ m := Finset.sum_le_sum fun m _ => by
          have hC : (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤
              42 * ((2 : ℝ) ^ 20) ^ m := by
            exact_mod_cast card_plaqCubeTouching_of_card_le (lo := lo) (L := L) p₀ m
          calc _ ≤ (42 * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 3 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
            _ = 42 * q3 ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q3]; ring
      _ = 42 * ∑ m ∈ Finset.Icc 1 N, q3 ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * (q3 ^ 1 / (1 - q3)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le (by positivity) (by linarith) 1 N) (by norm_num)
      _ ≤ 1 := by rw [pow_one, ← mul_div_assoc, div_le_one (by linarith : 0 < 1 - q3)]; linarith
  calc _ ≤ ∑ γ ∈ S₀.biUnion (fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀),
            lowTempActivity β γ * Real.exp (3 * aLow γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ p₀ ∈ S₀, ∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀,
          lowTempActivity β γ * Real.exp (3 * aLow γ) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ _p₀ ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => hTouch p₀
    _ = (S₀.card : ℝ) := by simp

/-! ### 3. `ℓ∞` Plaquette Distance & Box Margin Helpers -/

/-- `ℓ∞` coordinate distance between two plaquettes in `ℤ⁴`. -/
def plaqDistZ4 (p q : PlaqZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).sup fun ρ => (p.2 ρ - q.2 ρ).natAbs

lemma plaqDistZ4_self (p : PlaqZ4) : plaqDistZ4 p p = 0 := by simp [plaqDistZ4]

lemma plaqDistZ4_symm (p q : PlaqZ4) : plaqDistZ4 p q = plaqDistZ4 q p :=
  Finset.sup_congr rfl fun ρ _ => by rw [← Int.natAbs_neg, neg_sub]

lemma plaqDistZ4_tri (p r q : PlaqZ4) : plaqDistZ4 p q ≤ plaqDistZ4 p r + plaqDistZ4 r q := by
  refine Finset.sup_le fun ρ _ => ?_
  have h1 : (p.2 ρ - r.2 ρ).natAbs ≤ plaqDistZ4 p r :=
    Finset.le_sup (f := fun σ : Fin 4 => (p.2 σ - r.2 σ).natAbs) (Finset.mem_univ ρ)
  have h2 : (r.2 ρ - q.2 ρ).natAbs ≤ plaqDistZ4 r q :=
    Finset.le_sup (f := fun σ : Fin 4 => (r.2 σ - q.2 σ).natAbs) (Finset.mem_univ ρ)
  have h3 : (p.2 ρ - q.2 ρ).natAbs ≤ (p.2 ρ - r.2 ρ).natAbs + (r.2 ρ - q.2 ρ).natAbs := by
    have : p.2 ρ - q.2 ρ = (p.2 ρ - r.2 ρ) + (r.2 ρ - q.2 ρ) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

lemma plaqDistZ4_le_one_of_sharesCube {p q : PlaqZ4} (h : sharesCubeZ4 p q) :
    plaqDistZ4 p q ≤ 1 := by
  refine Finset.sup_le fun ρ _ => ?_
  have := plaqSite_step_of_sharesCube h ρ; omega

/-- Minimum `ℓ∞` distance from a plaquette `p` to the boundary of `[lo, lo + L]`:
`min_ρ min(p.2 ρ - lo ρ, lo ρ + L ρ - 1 - p.2 ρ)` (truncated at `0`). -/
def plaqBoxMarginZ4 (lo : SiteZ4) (L : Fin 4 → ℕ) (p : PlaqZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty fun ρ =>
    min (p.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - 1 - p.2 ρ).toNat

/-- Minimum `ℓ∞` boundary margin over all plaquettes in a 3-cube cluster `γ` (minus 1, truncated at 0),
so that any polymer touching the boundary or failing global closure at `∂[lo, lo + L]` has `clusterBoxDist = 0`. -/
def clusterBoxDist (lo : SiteZ4) (L : Fin 4 → ℕ) (γ : CubeClusterZ4) : ℕ :=
  (γ.plaqs.inf' γ.nonempty (plaqBoxMarginZ4 lo L)) - 1

lemma plaqBoxMarginZ4_le_add_dist (lo : SiteZ4) (L : Fin 4 → ℕ) (p q : PlaqZ4) :
    plaqBoxMarginZ4 lo L p ≤ plaqBoxMarginZ4 lo L q + plaqDistZ4 p q := by
  obtain ⟨ρ, _, hEq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun ρ : Fin 4 => min (q.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - 1 - q.2 ρ).toNat)
  have h1 : plaqBoxMarginZ4 lo L p ≤ min (p.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - 1 - p.2 ρ).toNat :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  have hD : (p.2 ρ - q.2 ρ).natAbs ≤ plaqDistZ4 p q :=
    Finset.le_sup (f := fun σ : Fin 4 => (p.2 σ - q.2 σ).natAbs) (Finset.mem_univ ρ)
  have hq : plaqBoxMarginZ4 lo L q = min (q.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - 1 - q.2 ρ).toNat := hEq
  omega

/-- Tight coordinate distance bound: any two plaquettes in a 3-cube-connected cluster `S` differ
in each coordinate by at most `S.card - 1`. -/
lemma cubeConnected_coord_dist_le_pred (α : Fin 4) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S →
      Relation.ReflTransGen (cubeAdjInZ4 S) p q → (p.2 α - q.2 α).natAbs ≤ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath
    by_cases hqp : q = p
    · subst hqp; simp
    · have hLift : ∀ {b}, Relation.ReflTransGen (cubeAdjInZ4 S) p b → b ≠ p →
          ∃ r ∈ S.erase p, sharesCubeZ4 p r ∧ Relation.ReflTransGen (cubeAdjInZ4 (S.erase p)) r b := by
        intro b hP; induction hP with
        | refl => intro hne; exact absurd rfl hne
        | @tail a c _ hac ihP =>
          intro hcp; by_cases hap : a = p
          · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
          · rcases ihP hap with ⟨r, hr, hpr, hra⟩
            exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
      rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
      have hErCard : (S.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hCard]
      have hn2 : 2 ≤ n := by
        have h1 : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩
        have h2 := Finset.card_erase_lt_of_mem hp; omega
      have hIH := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
      have hStep := plaqSite_step_of_sharesCube hpr α
      omega

lemma clusterBoxDist_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {γ γ' : CubeClusterZ4}
    (hInc : incompatCube γ γ') :
    clusterBoxDist lo L γ ≤ clusterBoxDist lo L γ' + γ'.plaqs.card := by
  rcases hInc with ⟨p, hp, q, hq, hSh⟩
  obtain ⟨r, hr, hrEq⟩ := Finset.exists_mem_eq_inf' γ'.nonempty (plaqBoxMarginZ4 lo L)
  have hP : γ.plaqs.inf' γ.nonempty (plaqBoxMarginZ4 lo L) ≤ plaqBoxMarginZ4 lo L p :=
    Finset.inf'_le _ hp
  have hPQ := plaqBoxMarginZ4_le_add_dist lo L p q
  have hQR := plaqBoxMarginZ4_le_add_dist lo L q r
  have hDpq : plaqDistZ4 p q ≤ 1 := plaqDistZ4_le_one_of_sharesCube hSh
  have hDqr : plaqDistZ4 q r ≤ γ'.plaqs.card - 1 :=
    Finset.sup_le fun ρ _ => cubeConnected_coord_dist_le_pred ρ γ'.plaqs.card γ'.plaqs rfl hq (γ'.connected q hq r hr)
  have hCardPos : 1 ≤ γ'.plaqs.card := Finset.card_pos.mpr γ'.nonempty
  unfold clusterBoxDist; rw [hrEq]; omega

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
