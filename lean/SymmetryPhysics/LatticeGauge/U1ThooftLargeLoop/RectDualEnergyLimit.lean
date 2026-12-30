/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.RectDualEnergyFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `T → ∞` Fejér-Kernel Static-Potential Limit for Rectangular Dual Coulomb Energy

Passes the exact 4D momentum-space formula (`RectDualEnergyFourier.lean`) for
`dualCoulombEnergy4D (dualRectSurfaceZ4 R T)` to the large-time limit `T → ∞` at every fixed
separation `R ≥ 1`:

1. `slicePot_zero`, `slicePot_le`, `continuousAt_slicePot_zero`: properties of the 3D momentum
   slice `F_R(θ) = (1 / (2π)³) ∫_{[-π, π)³} (4 sin²(R q₂ / 2)) / (λ₃(q) + 4 sin²(θ / 2)) dq`.
2. `fejer_limit`: general 1D Fejér-kernel convergence
   `(1 / (2π T)) ∫_{[-π, π)} F(θ) D_T(θ) dθ → F(0)` for bounded measurable `F` continuous at `0`.
3. `tendsto_dualCoulombEnergy4D_dualRectSurface_div_T`: for EVERY `R ≥ 1`,
   `dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / T → staticPotential3D R = 2 (green3D 0 - green3D R)`
   as `T → ∞`.
-/

open scoped Real BigOperators Topology
open Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-- 3D momentum slice `F_R(θ) = (1 / (2π)³) ∫_{q ∈ [-π, π)³} 4 sin²(R q₂ / 2) / (λ₃(q) + 4 sin²(θ / 2)) dq`. -/
private def slicePot (R : ℕ) (θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ q in brillouin3D, (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) /
      (lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2)

private lemma slicePot_zero (R : ℕ) : slicePot R 0 = staticPotential3D R := by
  unfold slicePot; rw [staticPotential3D_eq_fourier]
  simp only [zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero]

private lemma slicePot_nonneg (R : ℕ) (θ : ℝ) : 0 ≤ slicePot R θ :=
  mul_nonneg (by positivity) (integral_nonneg fun q => div_nonneg (by positivity)
    (add_nonneg (lapSymbol3D_nonneg q) (by positivity)))

private lemma slicePot_le (R : ℕ) (θ : ℝ) : slicePot R θ ≤ 4 * green3D 0 := by
  have hG0 : green3D 0 = (1 / (2 * Real.pi) ^ 3) * ∫ q in brillouin3D, 1 / lapSymbol3D q := by
    simpa using green3D_eq_fourier 0
  have hDom : IntegrableOn (fun q : Fin 3 → ℝ => 4 * (1 / lapSymbol3D q)) brillouin3D :=
    integrableOn_inv_lapSymbol3D.const_mul 4
  have hInt : IntegrableOn (fun q : Fin 3 → ℝ => (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) /
      (lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2)) brillouin3D := by
    have hC1 : Continuous (fun q : Fin 3 → ℝ => 4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) := by fun_prop
    have hC2 : Continuous (fun q : Fin 3 → ℝ => lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2) := by
      unfold lapSymbol3D; fun_prop
    refine hDom.mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (add_nonneg hq.le (by positivity))), mul_one_div]
    exact (div_le_div_of_nonneg_left (by positivity) hq (by linarith [sq_nonneg (Real.sin (θ / 2))])).trans
      (div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * q 2 / 2)]) hq.le)
  unfold slicePot
  rw [hG0, mul_left_comm]
  conv_rhs => rw [← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hInt hDom ?_) (show (0 : ℝ) ≤ 1 / (2 * Real.pi) ^ 3 by positivity)
  filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
  rw [mul_one_div]
  exact (div_le_div_of_nonneg_left (by positivity) hq (by linarith [sq_nonneg (Real.sin (θ / 2))])).trans
    (div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * q 2 / 2)]) hq.le)

private lemma continuousAt_slicePot_zero (R : ℕ) : ContinuousAt (slicePot R) 0 := by
  unfold slicePot; refine ContinuousAt.mul continuousAt_const ?_
  have hBound : IntegrableOn (fun q : Fin 3 → ℝ => 4 * (1 / lapSymbol3D q)) brillouin3D :=
    integrableOn_inv_lapSymbol3D.const_mul 4
  refine continuousAt_of_dominated (bound := fun q : Fin 3 → ℝ => 4 * (1 / lapSymbol3D q)) ?_ ?_ hBound ?_
  · refine Filter.Eventually.of_forall fun θ => ?_
    have hC1 : Continuous (fun q : Fin 3 → ℝ => 4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) := by fun_prop
    have hC2 : Continuous (fun q : Fin 3 → ℝ => lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2) := by
      unfold lapSymbol3D; fun_prop
    exact (hC1.measurable.div hC2.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ => ?_
    filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (add_nonneg hq.le (by positivity))), mul_one_div]
    exact (div_le_div_of_nonneg_left (by positivity) hq (by linarith [sq_nonneg (Real.sin (θ / 2))])).trans
      (div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * q 2 / 2)]) hq.le)
  · filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    have hDen : lapSymbol3D q + 4 * (Real.sin ((0 : ℝ) / 2)) ^ 2 ≠ 0 := by simp [hq.ne']
    exact ContinuousAt.div continuousAt_const (Continuous.continuousAt (by fun_prop)) hDen

private lemma fejer_limit {F : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hMeas : AEStronglyMeasurable F (volume.restrict (Set.Ico (-Real.pi) Real.pi)))
    (hBnd : ∀ θ ∈ Set.Ico (-Real.pi) Real.pi, |F θ| ≤ B) (hCont : ContinuousAt F 0) :
    Tendsto (fun T : ℕ => (1 / (2 * Real.pi * (T : ℝ))) *
      ∫ θ in Set.Ico (-Real.pi) Real.pi, F θ * dirichletSq T θ) atTop (𝓝 (F 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀Pos, hδ₀⟩ := Metric.continuousAt_iff.mp hCont (ε / 2) (by linarith)
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδPos : 0 < δ := lt_min hδ₀Pos (by positivity)
  have hδPi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hSinPos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set M : ℝ := (2 * B + 1) / ((Real.sin (δ / 2)) ^ 2 * (ε / 2)) + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt M
  refine ⟨max N₀ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTM : M < (T : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hT))
  have hIntD : IntegrableOn (dirichletSq T) (Set.Ico (-Real.pi) Real.pi) :=
    (continuous_dirichletSq T).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hIntFD : IntegrableOn (fun θ => F θ * dirichletSq T θ) (Set.Ico (-Real.pi) Real.pi) := by
    refine (hIntD.const_mul B).mono' (hMeas.mul (continuous_dirichletSq T).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dirichletSq_nonneg T θ)]
    exact mul_le_mul_of_nonneg_right (hBnd θ hθ) (dirichletSq_nonneg T θ)
  have hF0 : F 0 = (1 / (2 * Real.pi * (T : ℝ))) * ∫ θ in Set.Ico (-Real.pi) Real.pi, F 0 * dirichletSq T θ := by
    rw [integral_const_mul, integral_dirichletSq]
    have hDen : 2 * Real.pi * (T : ℝ) ≠ 0 := by positivity
    field_simp [hDen]
  rw [Real.dist_eq, hF0, ← mul_sub, ← integral_sub hIntFD (hIntD.const_mul (F 0)), abs_mul,
    abs_of_pos (show 0 < 1 / (2 * Real.pi * (T : ℝ)) by positivity)]
  have hDiffLe : |∫ θ in Set.Ico (-Real.pi) Real.pi, (F θ * dirichletSq T θ - F 0 * dirichletSq T θ)| ≤
      ∫ θ in Set.Ico (-Real.pi) Real.pi, |F θ - F 0| * dirichletSq T θ := by
    refine (abs_integral_le_integral_abs).trans_eq (setIntegral_congr_fun measurableSet_Ico fun θ _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (dirichletSq_nonneg T θ)]
  let near : Set ℝ := Set.Ioo (-δ) δ
  let far : Set ℝ := Set.Ico (-Real.pi) Real.pi \ near
  have hSplit : Set.Ico (-Real.pi) Real.pi = near ∪ far := by
    ext θ; simp only [Set.mem_union, near, far, Set.mem_sdiff, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · intro h; by_cases hN : -δ < θ ∧ θ < δ; exact Or.inl hN; exact Or.inr ⟨h, hN⟩
    · rintro (⟨h1, h2⟩ | ⟨h, _⟩); exact ⟨by linarith, by linarith⟩; exact h
  have hDisj : Disjoint near far := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hMeasFar : MeasurableSet far := measurableSet_Ico.diff measurableSet_Ioo
  have hIntAbs : IntegrableOn (fun θ => |F θ - F 0| * dirichletSq T θ) (Set.Ico (-Real.pi) Real.pi) :=
    (hIntFD.sub (hIntD.const_mul (F 0))).norm.congr (ae_of_all _ fun θ => by
      simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (dirichletSq_nonneg T θ)])
  have hNear : ∫ θ in near, |F θ - F 0| * dirichletSq T θ ≤ (ε / 2) * (2 * Real.pi * (T : ℝ)) := by
    calc ∫ θ in near, |F θ - F 0| * dirichletSq T θ
        ≤ ∫ θ in near, (ε / 2) * dirichletSq T θ :=
          setIntegral_mono_on (hIntAbs.mono_set (by rw [hSplit]; exact Set.subset_union_left))
            ((hIntD.mono_set (by rw [hSplit]; exact Set.subset_union_left)).const_mul _) measurableSet_Ioo fun θ hθ => by
              refine mul_le_mul_of_nonneg_right ?_ (dirichletSq_nonneg T θ)
              have hDist : dist θ 0 < δ₀ := by
                rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hθ.1, min_le_left δ₀ (Real.pi / 2)],
                  by linarith [hθ.2, min_le_left δ₀ (Real.pi / 2)]⟩
              exact (hδ₀ hDist).le
      _ = (ε / 2) * ∫ θ in near, dirichletSq T θ := integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ θ in Set.Ico (-Real.pi) Real.pi, dirichletSq T θ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hIntD (ae_of_all _ fun _ => dirichletSq_nonneg T _)
            (by rw [hSplit]; exact Set.subset_union_left.eventuallyLE)) (by linarith)
      _ = (ε / 2) * (2 * Real.pi * (T : ℝ)) := by rw [integral_dirichletSq]
  have hFar : ∫ θ in far, |F θ - F 0| * dirichletSq T θ ≤ (2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) * (2 * Real.pi) := by
    have hPt : ∀ θ ∈ far, |F θ - F 0| * dirichletSq T θ ≤ (2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) := fun θ hθ => by
      have h0In : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      have hDiff : |F θ - F 0| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hBnd θ hθ.1, hBnd 0 h0In])
      have hSinGe : Real.sin (δ / 2) ≤ |Real.sin (θ / 2)| := by
        have hGe : δ ≤ |θ| := by by_contra hLt; push Not at hLt; exact hθ.2 (abs_lt.mp hLt)
        have hLe : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.1, hθ.1.2.le⟩
        have hSinAbs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
          rcases le_or_gt 0 θ with h0 | h0
          · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1.2]))]
          · rw [abs_of_neg h0, ← abs_neg (Real.sin (θ / 2)), ← Real.sin_neg, ← neg_div,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1.1]))]
        rw [hSinAbs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hSqGe : (Real.sin (δ / 2)) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2))]; exact pow_le_pow_left₀ hSinPos.le hSinGe 2
      have hDir : dirichletSq T θ ≤ 1 / (Real.sin (δ / 2)) ^ 2 := by
        have hId := four_sin_sq_mul_dirichletSq T θ
        have h4 : 4 * (Real.sin (δ / 2)) ^ 2 * dirichletSq T θ ≤ 4 := by
          have h1 : 4 * (Real.sin (δ / 2)) ^ 2 * dirichletSq T θ ≤ 4 * (Real.sin (θ / 2)) ^ 2 * dirichletSq T θ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqGe (by norm_num)) (dirichletSq_nonneg T θ)
          have h2 : 4 * (Real.sin ((T : ℝ) * θ / 2)) ^ 2 ≤ 4 := by nlinarith [Real.sin_sq_le_one ((T : ℝ) * θ / 2)]
          linarith
        rw [le_div_iff₀ (pow_pos hSinPos 2)]; linarith
      exact mul_le_mul hDiff hDir (dirichletSq_nonneg T θ) (by linarith)
    have hVolFar : (volume far).toReal ≤ 2 * Real.pi := by
      have hLe : volume far ≤ volume (Set.Ico (-Real.pi) Real.pi) := measure_mono Set.sdiff_subset
      have hFin : volume (Set.Ico (-Real.pi) Real.pi) ≠ ⊤ := by simp [Real.volume_Ico]
      have hTo := ENNReal.toReal_mono hFin hLe
      simpa [Real.volume_Ico, ENNReal.toReal_ofReal Real.pi_pos.le,
        show Real.pi - -Real.pi = 2 * Real.pi by ring] using hTo
    have hM := setIntegral_mono_on (hIntAbs.mono_set Set.sdiff_subset)
      (integrableOn_const (C := (2 * B) * (1 / (Real.sin (δ / 2)) ^ 2))
        (hs := (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by simp [Real.volume_Ico])).ne))
      hMeasFar hPt
    simp only [setIntegral_const, smul_eq_mul, Measure.real] at hM
    exact hM.trans (by rw [mul_comm (volume far).toReal]; exact mul_le_mul_of_nonneg_left hVolFar (by positivity))
  have hSplitInt : ∫ θ in Set.Ico (-Real.pi) Real.pi, |F θ - F 0| * dirichletSq T θ =
      (∫ θ in near, |F θ - F 0| * dirichletSq T θ) + (∫ θ in far, |F θ - F 0| * dirichletSq T θ) := by
    rw [hSplit, setIntegral_union hDisj hMeasFar
      (hIntAbs.mono_set (by rw [hSplit]; exact Set.subset_union_left))
      (hIntAbs.mono_set (by rw [hSplit]; exact Set.subset_union_right))]
  have hFarSmall : (1 / (2 * Real.pi * (T : ℝ))) * ((2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) * (2 * Real.pi)) < ε / 2 := by
    rw [show (1 / (2 * Real.pi * (T : ℝ))) * ((2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) * (2 * Real.pi)) =
      (2 * B) / ((Real.sin (δ / 2)) ^ 2 * (T : ℝ)) by field_simp [Real.pi_pos.ne', hTPos.ne', hSinPos.ne']]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (2 * B + 1) / ((Real.sin (δ / 2)) ^ 2 * (ε / 2)) < (T : ℝ) := by dsimp [M] at hTM; linarith
    rw [div_lt_iff₀ (by positivity)] at h1; nlinarith
  have hNearVal : (1 / (2 * Real.pi * (T : ℝ))) * ((ε / 2) * (2 * Real.pi * (T : ℝ))) = ε / 2 := by
    field_simp [Real.pi_pos.ne', hTPos.ne']
  calc (1 / (2 * Real.pi * (T : ℝ))) * |∫ θ in Set.Ico (-Real.pi) Real.pi, (F θ * dirichletSq T θ - F 0 * dirichletSq T θ)|
      ≤ (1 / (2 * Real.pi * (T : ℝ))) * ((ε / 2) * (2 * Real.pi * (T : ℝ)) +
          (2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (hDiffLe.trans (by linarith)) (by positivity)
    _ = ε / 2 + (1 / (2 * Real.pi * (T : ℝ))) * ((2 * B) * (1 / (Real.sin (δ / 2)) ^ 2) * (2 * Real.pi)) := by
        rw [mul_add, hNearVal]
    _ < ε := by linarith

/-- **Exact `T → ∞` Static Potential Limit of Rectangular Dual Coulomb Energy:**
For EVERY fixed separation `R ≥ 1`,
`dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / T → staticPotential3D R = 2 * (green3D 0 - green3D R)`
as `T → ∞`. -/
theorem tendsto_dualCoulombEnergy4D_dualRectSurface_div_T (R : ℕ) :
    Tendsto (fun T : ℕ => dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ))
      atTop (𝓝 (staticPotential3D R)) := by
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)
  have hMP : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)
  have hSymm : ∀ (θ : ℝ) (q : Fin 3 → ℝ),
      e.symm (θ, q) 0 = q 0 ∧ e.symm (θ, q) 1 = q 1 ∧ e.symm (θ, q) 2 = q 2 ∧ e.symm (θ, q) 3 = θ :=
    fun θ q => ⟨rfl, rfl, rfl, rfl⟩
  have hFwd : ∀ (k : Fin 4 → ℝ),
      (e k).1 = k 3 ∧ (e k).2 0 = k 0 ∧ (e k).2 1 = k 1 ∧ (e k).2 2 = k 2 :=
    fun k => ⟨rfl, rfl, rfl, rfl⟩
  have hImg : e '' brillouin4D = Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D := by
    ext ⟨θ, q⟩; simp only [Set.mem_image, Set.mem_prod, brillouin4D, brillouin3D, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨k, hk, hEq⟩
      have hθ : k 3 = θ := (hFwd k).1.symm.trans (congrArg Prod.fst hEq)
      have hq0 : k 0 = q 0 := (hFwd k).2.1.symm.trans (congrFun (congrArg Prod.snd hEq) 0)
      have hq1 : k 1 = q 1 := (hFwd k).2.2.1.symm.trans (congrFun (congrArg Prod.snd hEq) 1)
      have hq2 : k 2 = q 2 := (hFwd k).2.2.2.symm.trans (congrFun (congrArg Prod.snd hEq) 2)
      refine ⟨hθ ▸ hk 3, fun i => ?_⟩
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · exact hq0 ▸ hk 0
      · exact hq1 ▸ hk 1
      · exact hq2 ▸ hk 2
    · rintro ⟨hθ, hq⟩
      refine ⟨e.symm (θ, q), fun ν => ?_, e.apply_symm_apply _⟩
      have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by omega
      rcases hν with rfl | rfl | rfl | rfl
      · rw [(hSymm θ q).1]; exact hq 0
      · rw [(hSymm θ q).2.1]; exact hq 1
      · rw [(hSymm θ q).2.2.1]; exact hq 2
      · rw [(hSymm θ q).2.2.2]; exact hθ
  have hLap4Eq : ∀ (θ : ℝ) (q : Fin 3 → ℝ),
      lapSymbol4D (e.symm (θ, q)) = lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2 := fun θ q => by
    unfold lapSymbol4D lapSymbol3D; rw [Fin.sum_univ_four, Fin.sum_univ_three]
    rw [(hSymm θ q).1, (hSymm θ q).2.1, (hSymm θ q).2.2.1, (hSymm θ q).2.2.2]
  have hIntFactor : ∀ (f : (Fin 4 → ℝ) → ℝ),
      (∫ k in brillouin4D, f k) = ∫ p in Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D, f (e.symm p) := fun f => by
    have hComp := hMP.setIntegral_preimage_emb e.measurableEmbedding (fun p => f (e.symm p))
      (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)
    have hPre : e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) = brillouin4D := by
      rw [← hImg, Set.preimage_image_eq _ e.injective]
    rw [hPre] at hComp; simpa [e.symm_apply_apply] using hComp
  have hRestrProd : volume.restrict (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) =
      (volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hIntInv4 : IntegrableOn (fun k : Fin 4 → ℝ => 1 / lapSymbol4D k) brillouin4D := by
    have hDom : Integrable (fun p : ℝ × (Fin 3 → ℝ) => 1 / lapSymbol3D p.2)
        ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ico])).mul_prod integrableOn_inv_lapSymbol3D).congr
        (ae_of_all _ fun _ => one_mul _)
    rw [← hRestrProd] at hDom
    have hComp : IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => 1 / lapSymbol4D (e.symm p))
        (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) := by
      have hC : Continuous (fun p : ℝ × (Fin 3 → ℝ) => lapSymbol4D (e.symm p)) := by
        have hEq : (fun p : ℝ × (Fin 3 → ℝ) => lapSymbol4D (e.symm p)) =
            fun p => lapSymbol3D p.2 + 4 * (Real.sin (p.1 / 2)) ^ 2 := funext fun ⟨θ, q⟩ => hLap4Eq θ q
        rw [hEq]; unfold lapSymbol3D; fun_prop
      refine hDom.mono' (continuous_const.measurable.div hC.measurable).aestronglyMeasurable ?_
      have hAE : ∀ᵐ p ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)),
          0 < lapSymbol3D p.2 :=
        Measure.quasiMeasurePreserving_snd.ae ae_lapSymbol3D_pos_brillouin3D
      rw [← hRestrProd] at hAE
      filter_upwards [hAE] with ⟨θ, q⟩ hq
      rw [hLap4Eq θ q, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (add_nonneg hq.le (by positivity)))]
      exact one_div_le_one_div_of_le hq (by linarith [sq_nonneg (Real.sin (θ / 2))])
    have hPre : e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) = brillouin4D := by
      rw [← hImg, Set.preimage_image_eq _ e.injective]
    have hBack := (hMP.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)).mpr hComp
    rw [hPre] at hBack
    exact hBack.congr (ae_of_all _ fun k => by simp [e.symm_apply_apply])
  let term1 (T : ℕ) : ℝ := (1 / (2 * Real.pi * (T : ℝ))) * ∫ θ in Set.Ico (-Real.pi) Real.pi, slicePot R θ * dirichletSq T θ
  let term2 (T : ℕ) : ℝ := (1 / ((2 * Real.pi) ^ 4 * (T : ℝ))) *
    ∫ k in brillouin4D, (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k
  have hSplitT : ∀ T : ℕ, 1 ≤ T → dualCoulombEnergy4D (dualRectSurfaceZ4 R T) / (T : ℝ) = term1 T + term2 T := fun T hT => by
    have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [dualCoulombEnergy4D_dualRectSurface_eq_fourier]
    have hInt1 : IntegrableOn (fun k : Fin 4 → ℝ =>
        (4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3)) / lapSymbol4D k) brillouin4D := by
      have hC1 : Continuous (fun k : Fin 4 → ℝ => 4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3)) :=
        (by fun_prop : Continuous fun k : Fin 4 → ℝ => 4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2).mul
          ((continuous_dirichletSq T).comp (continuous_apply 3))
      have hC2 : Continuous lapSymbol4D := by unfold lapSymbol4D; fun_prop
      refine (hIntInv4.const_mul (4 * (T : ℝ) ^ 2)).mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (dirichletSq_nonneg _ _)) (lapSymbol4D_nonneg k)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * k 2 / 2)]) (dirichletSq_le_sq T _)
          (dirichletSq_nonneg T _) (by norm_num)) (lapSymbol4D_nonneg k)
    have hInt2 : IntegrableOn (fun k : Fin 4 → ℝ =>
        (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k) brillouin4D := by
      have hC1 : Continuous (fun k : Fin 4 → ℝ => 4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) :=
        (by fun_prop : Continuous fun k : Fin 4 → ℝ => 4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2).mul
          ((continuous_dirichletSq R).comp (continuous_apply 2))
      have hC2 : Continuous lapSymbol4D := by unfold lapSymbol4D; fun_prop
      refine (hIntInv4.const_mul (4 * (R : ℝ) ^ 2)).mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (dirichletSq_nonneg _ _)) (lapSymbol4D_nonneg k)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by nlinarith [Real.sin_sq_le_one ((T : ℝ) * k 3 / 2)]) (dirichletSq_le_sq R _)
          (dirichletSq_nonneg R _) (by norm_num)) (lapSymbol4D_nonneg k)
    have hAdd : (∫ k in brillouin4D, (4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3) +
          4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k) =
        (∫ k in brillouin4D, (4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3)) / lapSymbol4D k) +
        (∫ k in brillouin4D, (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k) := by
      simp_rw [add_div]; exact integral_add hInt1 hInt2
    have hTerm1Eq : (1 / (2 * Real.pi) ^ 4) *
        (∫ k in brillouin4D, (4 * (Real.sin ((R : ℝ) * k 2 / 2)) ^ 2 * dirichletSq T (k 3)) / lapSymbol4D k) / (T : ℝ) =
        term1 T := by
      rw [hIntFactor, hRestrProd]
      have hCompInt : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
          (4 * (Real.sin ((R : ℝ) * (e.symm p) 2 / 2)) ^ 2 * dirichletSq T ((e.symm p) 3)) / lapSymbol4D (e.symm p))
          ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) := by
        rw [← hRestrProd]
        have hPre : e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) = brillouin4D := by
          rw [← hImg, Set.preimage_image_eq _ e.injective]
        have h1' : IntegrableOn ((fun p : ℝ × (Fin 3 → ℝ) =>
            (4 * (Real.sin ((R : ℝ) * (e.symm p) 2 / 2)) ^ 2 * dirichletSq T ((e.symm p) 3)) / lapSymbol4D (e.symm p)) ∘ e)
            (e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)) := by
          rw [hPre]; exact hInt1.congr (ae_of_all _ fun k => by simp [Function.comp_apply, e.symm_apply_apply])
        exact (hMP.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)).mp h1'
      rw [integral_prod _ hCompInt]
      have hInner : ∀ θ : ℝ,
          (∫ q in brillouin3D, (4 * (Real.sin ((R : ℝ) * (e.symm (θ, q)) 2 / 2)) ^ 2 *
              dirichletSq T ((e.symm (θ, q)) 3)) / lapSymbol4D (e.symm (θ, q))) =
            (2 * Real.pi) ^ 3 * (slicePot R θ * dirichletSq T θ) := fun θ => by
        have hSimpl : ∀ q : Fin 3 → ℝ,
            (4 * (Real.sin ((R : ℝ) * (e.symm (θ, q)) 2 / 2)) ^ 2 * dirichletSq T ((e.symm (θ, q)) 3)) /
              lapSymbol4D (e.symm (θ, q)) =
            ((4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / (lapSymbol3D q + 4 * (Real.sin (θ / 2)) ^ 2)) *
              dirichletSq T θ := fun q => by
          rw [hLap4Eq θ q, (hSymm θ q).2.2.1, (hSymm θ q).2.2.2, mul_div_right_comm]
        simp_rw [hSimpl]; rw [integral_mul_const]; unfold slicePot
        have hPi : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
        field_simp [hPi]
      simp_rw [hInner]; rw [integral_const_mul]; dsimp [term1]
      have hPi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hPi, hTPos.ne']
    rw [hAdd, mul_add, add_div, hTerm1Eq]; dsimp [term2]; congr 1; ring
  have hLim1 : Tendsto term1 atTop (𝓝 (staticPotential3D R)) := by
    rw [← slicePot_zero R]
    have hMeasS : AEStronglyMeasurable (slicePot R) (volume.restrict (Set.Ico (-Real.pi) Real.pi)) := by
      have hInt3 : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
          (4 * (Real.sin ((R : ℝ) * p.2 2 / 2)) ^ 2) / (lapSymbol3D p.2 + 4 * (Real.sin (p.1 / 2)) ^ 2))
          ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) := by
        have hDom := (integrableOn_const (μ := volume) (C := (4 : ℝ)) (s := Set.Ico (-Real.pi) Real.pi)
          (hs := by simp [Real.volume_Ico])).mul_prod integrableOn_inv_lapSymbol3D
        have hC1 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => 4 * (Real.sin ((R : ℝ) * p.2 2 / 2)) ^ 2) := by fun_prop
        have hC2 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => lapSymbol3D p.2 + 4 * (Real.sin (p.1 / 2)) ^ 2) := by
          unfold lapSymbol3D; fun_prop
        refine hDom.mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
        have hAE : ∀ᵐ p ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)),
            0 < lapSymbol3D p.2 :=
          Measure.quasiMeasurePreserving_snd.ae ae_lapSymbol3D_pos_brillouin3D
        filter_upwards [hAE] with ⟨θ, q⟩ hq
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (add_nonneg hq.le (by positivity))), mul_one_div]
        exact (div_le_div_of_nonneg_left (by positivity) hq (by linarith [sq_nonneg (Real.sin (θ / 2))])).trans
          (div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * q 2 / 2)]) hq.le)
      exact (hInt3.integral_prod_left.aestronglyMeasurable).const_mul _
    exact fejer_limit (B := 4 * green3D 0) (by linarith [green3D_zero_pos]) hMeasS
      (fun θ _ => by rw [abs_of_nonneg (slicePot_nonneg R θ)]; exact slicePot_le R θ)
      (continuousAt_slicePot_zero R)
  have hLim2 : Tendsto term2 atTop (𝓝 0) := by
    have hC0 : Tendsto (fun T : ℕ => (4 * (R : ℝ) ^ 2 * green3D 0) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_nonneg (by positivity) (integral_nonneg fun k =>
        div_nonneg (mul_nonneg (by positivity) (dirichletSq_nonneg _ _)) (lapSymbol4D_nonneg k))
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hG0 : (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, 1 / lapSymbol4D k ≤ green3D 0 := by
        rw [hIntFactor, hRestrProd]
        have hComp : Integrable (fun p : ℝ × (Fin 3 → ℝ) => 1 / lapSymbol4D (e.symm p))
            ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) := by
          rw [← hRestrProd]
          have hPre : e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D) = brillouin4D := by
            rw [← hImg, Set.preimage_image_eq _ e.injective]
          have h1' : IntegrableOn ((fun p : ℝ × (Fin 3 → ℝ) => 1 / lapSymbol4D (e.symm p)) ∘ e)
              (e ⁻¹' (Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)) := by
            rw [hPre]; exact hIntInv4.congr (ae_of_all _ fun k => by simp [Function.comp_apply, e.symm_apply_apply])
          exact (hMP.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ico (-Real.pi) Real.pi ×ˢ brillouin3D)).mp h1'
        have hDom : Integrable (fun p : ℝ × (Fin 3 → ℝ) => 1 / lapSymbol3D p.2)
            ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) :=
          ((integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ico])).mul_prod integrableOn_inv_lapSymbol3D).congr
            (ae_of_all _ fun _ => one_mul _)
        have hMono : (∫ p, 1 / lapSymbol4D (e.symm p) ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D))) ≤
            ∫ p, 1 / lapSymbol3D p.2 ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) := by
          refine integral_mono_ae hComp hDom ?_
          have hAE : ∀ᵐ p ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)),
              0 < lapSymbol3D p.2 :=
            Measure.quasiMeasurePreserving_snd.ae ae_lapSymbol3D_pos_brillouin3D
          filter_upwards [hAE] with ⟨θ, q⟩ hq
          rw [hLap4Eq θ q]; exact one_div_le_one_div_of_le hq (by linarith [sq_nonneg (Real.sin (θ / 2))])
        have hEval : (1 / (2 * Real.pi) ^ 4) *
            ∫ p, 1 / lapSymbol3D p.2 ∂((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict brillouin3D)) =
            green3D 0 := by
          rw [integral_prod _ hDom]
          simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico,
            sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi)]
          have hG := green3D_eq_fourier 0; simp only [Nat.cast_zero, zero_mul, Real.cos_zero] at hG
          rw [hG, show Real.pi + Real.pi = 2 * Real.pi by ring, ← mul_assoc]
          congr 1
          have hPi : 2 * Real.pi ≠ 0 := by positivity
          field_simp [hPi]
        rw [← hEval]; exact mul_le_mul_of_nonneg_left hMono (by positivity)
      have hInt2 : IntegrableOn (fun k : Fin 4 → ℝ =>
          (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k) brillouin4D := by
        have hC1 : Continuous (fun k : Fin 4 → ℝ => 4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) :=
          (by fun_prop : Continuous fun k : Fin 4 → ℝ => 4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2).mul
            ((continuous_dirichletSq R).comp (continuous_apply 2))
        have hC2 : Continuous lapSymbol4D := by unfold lapSymbol4D; fun_prop
        refine (hIntInv4.const_mul (4 * (R : ℝ) ^ 2)).mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
        filter_upwards with k
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (dirichletSq_nonneg _ _)) (lapSymbol4D_nonneg k)), mul_one_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (by nlinarith [Real.sin_sq_le_one ((T : ℝ) * k 3 / 2)]) (dirichletSq_le_sq R _)
            (dirichletSq_nonneg R _) (by norm_num)) (lapSymbol4D_nonneg k)
      have hIntLe : (∫ k in brillouin4D, (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k) ≤
          (4 * (R : ℝ) ^ 2) * ∫ k in brillouin4D, 1 / lapSymbol4D k := by
        rw [← integral_const_mul]
        refine integral_mono hInt2 (hIntInv4.const_mul _) fun k => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (by nlinarith [Real.sin_sq_le_one ((T : ℝ) * k 3 / 2)]) (dirichletSq_le_sq R _)
            (dirichletSq_nonneg R _) (by norm_num)) (lapSymbol4D_nonneg k)
      dsimp [term2]
      calc (1 / ((2 * Real.pi) ^ 4 * (T : ℝ))) *
              ∫ k in brillouin4D, (4 * (Real.sin ((T : ℝ) * k 3 / 2)) ^ 2 * dirichletSq R (k 2)) / lapSymbol4D k
          ≤ (1 / ((2 * Real.pi) ^ 4 * (T : ℝ))) * ((4 * (R : ℝ) ^ 2) * ∫ k in brillouin4D, 1 / lapSymbol4D k) :=
            mul_le_mul_of_nonneg_left hIntLe (by positivity)
        _ = (4 * (R : ℝ) ^ 2) * ((1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, 1 / lapSymbol4D k) / (T : ℝ) := by ring
        _ ≤ (4 * (R : ℝ) ^ 2 * green3D 0) / (T : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG0 (show (0 : ℝ) ≤ 4 * (R : ℝ) ^ 2 by positivity)) hTPos.le
  have hSum : Tendsto (fun T : ℕ => term1 T + term2 T) atTop (𝓝 (staticPotential3D R)) := by
    simpa using hLim1.add hLim2
  exact hSum.congr' (by filter_upwards [eventually_ge_atTop 1] with T hT; exact (hSplitT T hT).symm)

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
