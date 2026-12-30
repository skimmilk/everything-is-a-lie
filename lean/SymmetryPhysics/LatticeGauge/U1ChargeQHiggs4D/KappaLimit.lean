/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.U1ChargeQHiggsModel

/-!
# Exact Finite-Volume `κ → ∞` Reduction to 4D `ℤ_q` Villain Lattice Gauge Theory

Establishes the continuous `κ → ∞` limit of the unified 4D `U(1)` charge-`q` gauge–Higgs model
(`q ≥ 1`, `β > 0`) taken in **finite volume `Λ_L` first**:

1. **Continuous-`κ` Exponential `ℤ_q` Dirac Comb (`tendsto_expCosComb_real_u1Torus`):**
   Generalizes `tendsto_expCosComb_u1Torus` from `M : ℕ` to continuous `κ : ℝ → ∞`.
2. **Exact Finite-Volume `κ → ∞` Reduction (`tendsto_u1ChargeQ_to_znVillain_expect`,
   `tendsto_u1ChargeQ_wilson_to_znVillain`):**
   For every finite box `Λ_L`, every `q ≥ 1`, every `β > 0`, and every continuous observable
   `F : BoxConfig4D L → ℝ`, the unitary-gauge expectation converges as `κ → ∞` to the 4D `ℤ_q`
   Villain lattice gauge theory obtained by restricting `villainWeightU1 β` to the subgroup
   `znToU1 q : ZMod q →+ U1` at the **exact same coupling `β`**
   (`znVillainWeight q β a = villainWeightU1 β (znToU1 q a)`).
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

private def expCosKernelR (κ : ℝ) (u : U1) : ℝ := Real.exp (κ * u1Cos u)

private lemma expCosKernelR_pos (κ : ℝ) (u : U1) : 0 < expCosKernelR κ u := Real.exp_pos _

@[fun_prop] private lemma continuous_expCosKernelR (κ : ℝ) : Continuous (expCosKernelR κ) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)

private lemma expCosKernelR_ratio_tail {η : ℝ} (hη0 : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : ℝ}, 0 ≤ κ → ∀ u : U1, u1Cos u ≤ 1 - 2 * η →
      expCosKernelR κ u / (∫ v : U1, expCosKernelR κ v ∂u1HaarMeasure) ≤ C * Real.exp (-η * κ) := by
  let U : Set U1 := { v : U1 | 1 - η < u1Cos v }
  have hOpen : IsOpen U := isOpen_lt continuous_const continuous_u1Cos
  have hMeasPos : 0 < (u1HaarMeasure U).toReal :=
    ENNReal.toReal_pos (hOpen.measure_pos u1HaarMeasure ⟨0, by simp [U, u1Cos_zero]; linarith⟩).ne' (measure_ne_top _ _)
  refine ⟨(u1HaarMeasure U).toReal⁻¹, by positivity, fun {κ} hκ u hu => ?_⟩
  have hZge : (u1HaarMeasure U).toReal * Real.exp (κ * (1 - η)) ≤
      ∫ v : U1, expCosKernelR κ v ∂u1HaarMeasure := by
    have hLe := integral_mono ((integrable_const (μ := u1HaarMeasure) (Real.exp (κ * (1 - η)))).indicator hOpen.measurableSet)
      ((continuous_expCosKernelR κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun v => by
        by_cases hv : v ∈ U
        · rw [Set.indicator_of_mem hv]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hv) hκ)
        · rw [Set.indicator_of_notMem hv]; exact (expCosKernelR_pos κ v).le
    rwa [integral_indicator_const _ hOpen.measurableSet, smul_eq_mul, Measure.real_def] at hLe
  have hNumLe : expCosKernelR κ u ≤ Real.exp (κ * (1 - 2 * η)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hκ)
  have hDenPos : 0 < (u1HaarMeasure U).toReal * Real.exp (κ * (1 - η)) := mul_pos hMeasPos (Real.exp_pos _)
  calc expCosKernelR κ u / (∫ v : U1, expCosKernelR κ v ∂u1HaarMeasure)
      ≤ Real.exp (κ * (1 - 2 * η)) / ((u1HaarMeasure U).toReal * Real.exp (κ * (1 - η))) :=
        div_le_div₀ (Real.exp_pos _).le hNumLe hDenPos hZge
    _ = (u1HaarMeasure U).toReal⁻¹ * (Real.exp (κ * (1 - 2 * η)) / Real.exp (κ * (1 - η))) := by ring
    _ = (u1HaarMeasure U).toReal⁻¹ * Real.exp (-η * κ) := by rw [← Real.exp_sub]; congr 2; ring

private lemma tendsto_expCosId_real_u1Torus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun κ : ℝ =>
      (∫ φ : U1Torus ι, F φ * (∏ i : ι, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) /
      (∫ φ : U1Torus ι, (∏ i : ι, expCosKernelR κ (φ i)) ∂(μU1Torus ι))) atTop (nhds (F 0)) := by
  by_cases hEmpty : IsEmpty ι
  · have hEq : ∀ φ : U1Torus ι, φ = 0 := fun φ => funext fun i => (hEmpty.false i).elim
    refine tendsto_const_nhds.congr fun κ => ?_
    simp_rw [hEq, Finset.univ_eq_empty, Finset.prod_empty, mul_one]; simp
  · have hCardPos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hEmpty)
    have hDenEq : ∀ κ : ℝ, (∫ φ : U1Torus ι, (∏ i : ι, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) =
        (z1HiggsR κ) ^ Fintype.card ι := fun κ => by
      unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp [expCosKernelR, z1HiggsR]
    have hDenPos : ∀ κ : ℝ, 0 < ∫ φ : U1Torus ι, (∏ i : ι, expCosKernelR κ (φ i)) ∂(μU1Torus ι) := fun κ => by
      rw [hDenEq]; exact pow_pos (z1HiggsR_pos κ) _
    have hDiffEq : ∀ κ : ℝ,
        (∫ φ, F φ * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) /
          (∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) - F 0 =
        (∫ φ, (F φ - F 0) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) /
          (∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) := fun κ => by
      have hK : Continuous (fun φ : U1Torus ι => ∏ i, expCosKernelR κ (φ i)) :=
        continuous_finsetProd _ fun i _ => (continuous_expCosKernelR κ).comp (continuous_apply i)
      have hI1 : Integrable (fun φ => F φ * ∏ i, expCosKernelR κ (φ i)) (μU1Torus ι) :=
        (hF.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun φ => F 0 * ∏ i, expCosKernelR κ (φ i)) (μU1Torus ι) :=
        (continuous_const.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hSub : (∫ φ, F φ * ∏ i, expCosKernelR κ (φ i) ∂(μU1Torus ι)) -
          F 0 * ∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι) =
          ∫ φ, (F φ - F 0) * ∏ i, expCosKernelR κ (φ i) ∂(μU1Torus ι) := by
        rw [← integral_const_mul, ← integral_sub hI1 hI2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by ring)
      rw [div_sub' (hDenPos κ).ne', mul_comm _ (F 0), hSub]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.sub continuous_const).continuousOn
    have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Set.mem_univ _))
    let V : Set (U1Torus ι) := { φ | |F φ - F 0| < ε / 2 }
    have hOpenV : IsOpen V := isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
    by_cases hVc : Vᶜ.Nonempty
    · let Φ : U1Torus ι → ℝ := fun φ => ∑ i : ι, (1 - u1Cos (φ i))
      have hContΦ : Continuous Φ := continuous_finsetSum _ fun i _ => continuous_const.sub (continuous_u1Cos.comp (continuous_apply i))
      obtain ⟨φ₀, hφ₀, hMinΦ⟩ := hOpenV.isClosed_compl.isCompact.exists_isMinOn hVc hContΦ.continuousOn
      have hΦpos : 0 < Φ φ₀ := by
        have hnn : ∀ i : ι, 0 ≤ 1 - u1Cos (φ₀ i) := fun i => by linarith [(abs_le.mp (abs_u1Cos_le_one (φ₀ i))).2]
        rcases lt_or_eq_of_le (Finset.sum_nonneg fun i _ => hnn i) with hpos | h0
        · exact hpos
        · exfalso; apply hφ₀
          have hEq0 : φ₀ = 0 := funext fun i => (u1Cos_eq_one_iff (φ₀ i)).mp (by
            have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h0.symm i (Finset.mem_univ i); linarith)
          rw [hEq0]; simp [V]; linarith
      let η : ℝ := Φ φ₀ / (2 * (Fintype.card ι : ℝ))
      have hη0 : 0 < η := div_pos hΦpos (by positivity)
      obtain ⟨C, hCnn, hTail⟩ := expCosKernelR_ratio_tail hη0
      have hExpLim : Tendsto (fun κ : ℝ => B * (Fintype.card ι : ℝ) * C * Real.exp (-η * κ)) atTop (nhds 0) := by
        have hNeg : Tendsto (fun κ : ℝ => -η * κ) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη0) tendsto_id
        have hE : Tendsto (fun κ : ℝ => Real.exp (-η * κ)) atTop (nhds 0) := Real.tendsto_exp_atBot.comp hNeg
        simpa only [mul_zero] using hE.const_mul (B * (Fintype.card ι : ℝ) * C)
      obtain ⟨κ₀, hκ₀⟩ := (Metric.tendsto_atTop.mp hExpLim) (ε / 2) (by linarith)
      refine ⟨max κ₀ 0, fun κ hκ => ?_⟩
      have hκnn : 0 ≤ κ := (le_max_right _ _).trans hκ
      have hBoundK : B * (Fintype.card ι : ℝ) * C * Real.exp (-η * κ) < ε / 2 := by
        have h := hκ₀ κ ((le_max_left _ _).trans hκ)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      rw [Real.dist_eq, hDiffEq κ, abs_div, abs_of_pos (hDenPos κ)]
      let Z1 : ℝ := z1HiggsR κ; have hZ1pos : 0 < Z1 := z1HiggsR_pos κ
      let pK : U1 → ℝ := fun u => expCosKernelR κ u / Z1
      have hpKnn : ∀ u, 0 ≤ pK u := fun u => div_nonneg (expCosKernelR_pos κ u).le hZ1pos.le
      have hpKint : ∫ u : U1, pK u ∂u1HaarMeasure = 1 := by
        dsimp only [pK, expCosKernelR]; rw [integral_div]; exact div_self hZ1pos.ne'
      have hDivEq : |∫ φ, (F φ - F 0) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)| /
            (∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) =
          |∫ φ, (F φ - F 0) * (∏ i, pK (φ i)) ∂(μU1Torus ι)| := by
        rw [hDenEq κ, show (∫ φ, (F φ - F 0) * (∏ i, pK (φ i)) ∂(μU1Torus ι)) =
            (∫ φ, (F φ - F 0) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)) / Z1 ^ Fintype.card ι from by
          rw [← integral_div]; refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
          dsimp only [pK]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]; ring,
          abs_div, abs_of_pos (pow_pos hZ1pos _)]
      rw [hDivEq]
      have hPtLe : ∀ φ : U1Torus ι,
          |(F φ - F 0) * (∏ i, pK (φ i))| ≤
            (ε / 2) * (∏ i, pK (φ i)) + B * ∑ j : ι, (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i)) := fun φ => by
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hpKnn (φ i))]
        by_cases hφ : φ ∈ V
        · have h1 := mul_le_mul_of_nonneg_right (le_of_lt hφ) (Finset.prod_nonneg (s := Finset.univ) fun i _ => hpKnn (φ i))
          have h2 : 0 ≤ B * ∑ j : ι, (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i)) :=
            mul_nonneg hBnn (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpKnn (φ i)))
          linarith
        · have hΦge : Φ φ₀ ≤ Φ φ := hMinΦ hφ
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, u1Cos (φ j₀) ≤ 1 - 2 * η := by
            have : Nonempty ι := not_isEmpty_iff.mp hEmpty
            by_contra hAll; push Not at hAll
            have hSumLt : Φ φ < (Fintype.card ι : ℝ) * (2 * η) := by
              calc Φ φ = ∑ i : ι, (1 - u1Cos (φ i)) := rfl
                _ < ∑ _i : ι, (2 * η) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by linarith [hAll i]
                _ = (Fintype.card ι : ℝ) * (2 * η) := by simp
            have hEqΦ : (Fintype.card ι : ℝ) * (2 * η) = Φ φ₀ := by dsimp only [η]; field_simp [(Nat.cast_pos.mpr hCardPos).ne']
            linarith
          have hProdLe : (∏ i : ι, pK (φ i)) ≤ (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j₀, pK (φ i)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => pK (φ i)) (Finset.mem_univ j₀)]
            exact mul_le_mul_of_nonneg_right (hTail hκnn (φ j₀) hj₀) (Finset.prod_nonneg fun i _ => hpKnn (φ i))
          have hSingleLe := Finset.single_le_sum (f := fun j => (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i)))
            (fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpKnn (φ i))) (Finset.mem_univ j₀)
          have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hB φ (Set.mem_univ _))
            (hProdLe.trans hSingleLe) (Finset.prod_nonneg fun i _ => hpKnn (φ i)) hBnn
          have h2 : 0 ≤ (ε / 2) * (∏ i, pK (φ i)) := mul_nonneg (by linarith) (Finset.prod_nonneg fun i _ => hpKnn (φ i))
          linarith
      have hContPK : Continuous pK := (continuous_expCosKernelR κ).div_const Z1
      have hIntProd1 : ∫ φ : U1Torus ι, (∏ i, pK (φ i)) ∂(μU1Torus ι) = 1 := by
        unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp [hpKint]
      have hIntErase : ∀ j : ι, ∫ φ : U1Torus ι, (∏ i ∈ Finset.univ.erase j, pK (φ i)) ∂(μU1Torus ι) = 1 := fun j => by
        have hEq : (fun φ : U1Torus ι => ∏ i ∈ Finset.univ.erase j, pK (φ i)) =
            fun φ => ∏ i : ι, (if i = j then 1 else pK (φ i)) := funext fun φ => by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then 1 else pK (φ i)) (Finset.mem_univ j),
            if_pos rfl, one_mul]
          exact Finset.prod_congr rfl fun i hi => (if_neg (Finset.ne_of_mem_erase hi)).symm
        rw [hEq]; unfold μU1Torus
        rw [integral_fintype_prod_eq_prod (f := fun i u => if i = j then 1 else pK u)]
        exact Finset.prod_eq_one fun i _ => by by_cases hij : i = j <;> simp [hij, hpKint]
      have hI1 : Integrable (fun φ : U1Torus ι => (ε / 2) * (∏ i, pK (φ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPK.comp (continuous_apply i))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun φ : U1Torus ι => B * ∑ j : ι, (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_finsetProd _ fun i _ => hContPK.comp (continuous_apply i)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc |∫ φ, (F φ - F 0) * (∏ i, pK (φ i)) ∂(μU1Torus ι)|
          = ‖∫ φ, (F φ - F 0) * (∏ i, pK (φ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ φ, ‖(F φ - F 0) * (∏ i, pK (φ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
        _ ≤ ∫ φ, ((ε / 2) * (∏ i, pK (φ i)) + B * ∑ j : ι, (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i))) ∂(μU1Torus ι) :=
            integral_mono (((hF.sub continuous_const).mul (continuous_finsetProd _ fun i _ => hContPK.comp (continuous_apply i))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).norm (hI1.add hI2) fun φ => by rw [Real.norm_eq_abs]; exact hPtLe φ
        _ = ε / 2 + B * (Fintype.card ι : ℝ) * C * Real.exp (-η * κ) := by
            rw [integral_add hI1 hI2, integral_const_mul, hIntProd1, mul_one, integral_const_mul,
              integral_finsetSum (f := fun j (φ : U1Torus ι) => (C * Real.exp (-η * κ)) * (∏ i ∈ Finset.univ.erase j, pK (φ i))) _
                fun j _ => (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPK.comp (continuous_apply i))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)]
            simp_rw [integral_const_mul, hIntErase, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ < ε := by linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      refine ⟨0, fun κ _ => ?_⟩
      rw [Real.dist_eq, hDiffEq κ, abs_div, abs_of_pos (hDenPos κ), div_lt_iff₀ (hDenPos κ)]
      have hK : Continuous (fun φ : U1Torus ι => ∏ i, expCosKernelR κ (φ i)) :=
        continuous_finsetProd _ fun i _ => (continuous_expCosKernelR κ).comp (continuous_apply i)
      calc |∫ φ, (F φ - F 0) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)|
          = ‖∫ φ, (F φ - F 0) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ φ, ‖(F φ - F 0) * (∏ i, expCosKernelR κ (φ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
        _ ≤ ∫ φ, (ε / 2) * (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι) :=
            integral_mono (((hF.sub continuous_const).mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
              ((continuous_const.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun φ => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (expCosKernelR_pos κ _).le)]
                have hφ : φ ∈ V := hVc.symm ▸ Set.mem_univ φ
                exact mul_le_mul_of_nonneg_right (le_of_lt hφ) (Finset.prod_nonneg fun i _ => (expCosKernelR_pos κ _).le)
        _ = (ε / 2) * ∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι) := integral_const_mul _ _
        _ < ε * ∫ φ, (∏ i, expCosKernelR κ (φ i)) ∂(μU1Torus ι) := by nlinarith [hDenPos κ]

/-- **Continuous-`κ` Exponential `ℤ_q` Dirac Comb on `U1Torus ι` (`∀ q ≥ 1`).** -/
theorem tendsto_expCosComb_real_u1Torus {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun κ : ℝ =>
      (∫ θ : U1Torus ι, F θ * (∏ i : ι, higgsLinkWeight q κ (θ i)) ∂(μU1Torus ι)) /
      (∫ θ : U1Torus ι, (∏ i : ι, higgsLinkWeight q κ (θ i)) ∂(μU1Torus ι)))
      atTop (nhds (((q : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod q, F (fun i => znToU1 q (a i)))) := by
  obtain ⟨barF, hBar, hPull, hBar0⟩ := znAvg_descends q hF
  rw [← hBar0]
  refine (tendsto_expCosId_real_u1Torus barF hBar).congr fun κ => ?_
  let K : U1Torus ι → ℝ := fun φ => ∏ i : ι, expCosKernelR κ (φ i)
  have hContK : Continuous K := continuous_finsetProd _ fun i _ => (continuous_expCosKernelR κ).comp (continuous_apply i)
  have hNum := integral_mul_comp_nsmul q hF hContK hBar hPull
  have hDen := integral_u1Torus_nsmul q K hContK
  dsimp only [K, expCosKernelR, higgsLinkWeight] at hNum hDen ⊢
  simp only [Pi.smul_apply] at hNum hDen
  rw [hNum, hDen]

lemma continuous_boxVillainWeight' (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) :
    Continuous (boxVillainWeight L β) :=
  continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp (continuous_boxPlaqAngle L p)

/-- **Exact Finite-Volume `κ → ∞` Reduction to 4D `ℤ_q` Villain Lattice Gauge Theory:**
Taken in finite volume `Λ_L` first, for every `L`, `q ≥ 1`, `β > 0`, and every continuous observable
`F : BoxConfig4D L → ℝ`, the unitary-gauge expectation converges as `κ → ∞` to the 4D `ℤ_q`
Villain expectation at the **exact same coupling `β`** (`znVillainWeight q β a = villainWeightU1 β (znToU1 q a)`). -/
theorem tendsto_u1ChargeQ_to_znVillain_expect (L : Fin 4 → ℕ) (q : ℕ) [NeZero q]
    {β : ℝ} (hβ : 0 < β) (F : BoxConfig4D L → ℝ) (hF : Continuous F) :
    Tendsto (fun κ : ℝ =>
      (∫ A : BoxConfig4D L, F A * u1ChargeQUnitaryWeight L q β κ A ∂(μBox4D L)) /
        u1ChargeQUnitaryZ L q β κ)
      atTop (nhds ((∑ a : ZNBoxConfig L q, F (fun e => znToU1 q (a e)) * znFreeWeight L q β a) /
        (∑ a : ZNBoxConfig L q, znFreeWeight L q β a))) := by
  have hLimF := tendsto_expCosComb_real_u1Torus (ι := BoxCell L 1) q
    (fun A => F A * boxVillainWeight L β A) (hF.mul (continuous_boxVillainWeight' L hβ))
  have hLimW := tendsto_expCosComb_real_u1Torus (ι := BoxCell L 1) q
    (boxVillainWeight L β) (continuous_boxVillainWeight' L hβ)
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hZeq : ∑ a : ZNBoxConfig L q, boxVillainWeight L β (fun e => znToU1 q (a e)) =
      ∑ a : ZNBoxConfig L q, znFreeWeight L q β a :=
    Finset.sum_congr rfl fun a _ => boxVillainWeight_znToU1 L q β a
  have hSumPos : 0 < ∑ a : ZNBoxConfig L q, znFreeWeight L q β a :=
    Finset.sum_pos (fun a _ => znFreeWeight_pos L q hβ a) Finset.univ_nonempty
  have hDenNe : ((q : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
      ∑ a : ZNBoxConfig L q, boxVillainWeight L β (fun e => znToU1 q (a e)) ≠ 0 := by
    rw [hZeq]; exact (mul_pos (by positivity) hSumPos).ne'
  have hDiv := hLimF.div hLimW hDenNe
  have hLimEq : (((q : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
      ∑ a : ZNBoxConfig L q, F (fun e => znToU1 q (a e)) * boxVillainWeight L β (fun e => znToU1 q (a e))) /
      (((q : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
        ∑ a : ZNBoxConfig L q, boxVillainWeight L β (fun e => znToU1 q (a e))) =
      (∑ a : ZNBoxConfig L q, F (fun e => znToU1 q (a e)) * znFreeWeight L q β a) /
        (∑ a : ZNBoxConfig L q, znFreeWeight L q β a) := by
    rw [mul_div_mul_left _ _ (by positivity), hZeq]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [boxVillainWeight_znToU1]
  rw [hLimEq] at hDiv
  refine hDiv.congr fun κ => ?_
  set c : ℝ := (Real.sqrt (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2)
  have hcPos : 0 < c := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  set Zκ : ℝ := ∫ A : BoxConfig4D L, (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L)
  have hZκPos : 0 < Zκ := by
    dsimp only [Zκ]; unfold μBox4D; rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_pos fun _ _ => by rw [integral_higgsLinkWeight]; exact z1HiggsR_pos κ
  have hNumEq : (∫ A : BoxConfig4D L, F A * u1ChargeQUnitaryWeight L q β κ A ∂(μBox4D L)) =
      c * ∫ A : BoxConfig4D L, (F A * boxVillainWeight L β A) * (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    change F A * u1ChargeQUnitaryWeight L q β κ A = _
    rw [u1ChargeQUnitaryWeight_eq_scaled L q hβ κ A]; ring
  have hDenEq : u1ChargeQUnitaryZ L q β κ =
      c * ∫ A : BoxConfig4D L, boxVillainWeight L β A * (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L) := by
    unfold u1ChargeQUnitaryZ; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A => u1ChargeQUnitaryWeight_eq_scaled L q hβ κ A)
  change ((∫ A : BoxConfig4D L, (F A * boxVillainWeight L β A) * (∏ e, higgsLinkWeight q κ (A e)) ∂(μBox4D L)) / Zκ) /
      ((∫ A : BoxConfig4D L, boxVillainWeight L β A * (∏ e, higgsLinkWeight q κ (A e)) ∂(μBox4D L)) / Zκ) = _
  rw [div_div_div_cancel_right₀ hZκPos.ne', hNumEq, hDenEq, mul_div_mul_left _ _ hcPos.ne']

/-- **Exact Finite-Volume `κ → ∞` Convergence of Wilson Loops to 4D `ℤ_q` Villain (`∀ L, q ≥ 1, β > 0`).** -/
theorem tendsto_u1ChargeQ_wilson_to_znVillain (L : Fin 4 → ℕ) (q : ℕ) [NeZero q]
    {β : ℝ} (hβ : 0 < β) (r : ℤ) (J : BCochain ℤ L 1) :
    Tendsto (fun κ : ℝ => u1ChargeQUnitaryWilsonExpectRe L q β κ r J) atTop
      (nhds (znFreeWilsonExpectRe L q β (fun e => ((r * J e : ℤ) : ZMod q)))) := by
  have h := tendsto_u1ChargeQ_to_znVillain_expect L q hβ (u1TorusCos (fun e => r * J e)) (continuous_u1TorusCos _)
  have hEq : (∑ a : ZNBoxConfig L q, u1TorusCos (fun e => r * J e) (fun e => znToU1 q (a e)) * znFreeWeight L q β a) /
      (∑ a : ZNBoxConfig L q, znFreeWeight L q β a) =
      znFreeWilsonExpectRe L q β (fun e => ((r * J e : ℤ) : ZMod q)) := by
    rw [znFreeWilsonExpectRe_eq_ratio]; congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [u1TorusCos_znToU1_int]
  rwa [hEq] at h

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
