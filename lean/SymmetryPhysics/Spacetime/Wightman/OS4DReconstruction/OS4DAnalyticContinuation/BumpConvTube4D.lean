/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.MultiEtaBoundary4D
import Mathlib.Analysis.Complex.Liouville

/-!
# Bump-Convolved Forward-Tube Kernel and Antilinear Holomorphy

Constructs the Gevrey-bump-convolved forward-tube kernel `bumpConvTube4D` and proves its global
`ℂ`-holomorphy along with the antilinear inner-product holomorphy helper:

1. `wickOfRightPolytube`: holomorphic embedding `(w, y) ↦ (i w_k, y_k)` from
   `RightPolytube (Fin m) × (ℝ³)^m` into `ForwardTube m`.
2. `bumpConvTube4D`: convolution of `tubeLaplace m (osWightmanDiff4D E m)` along `wickOfRightPolytube`
   against a product of `(m + 1)` Gevrey bumps with individual widths `ε_vec : Fin (m + 1) → ℝ`.
3. `bumpConvTube4D_differentiableOn`: global `ℂ`-holomorphy in `w ∈ RightPolytube (Fin m)`.
4. `differentiableOn_inner_comp_star`: `ℂ`-holomorphy of `z ↦ ⟪g (star z), v⟫_ℂ` for any
   `ℂ`-holomorphic Hilbert-space-valued map `g` on a conjugation-invariant open set.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Complex Right-Polytube Embedding into `ForwardTube m` -/

/-- Embedding of `(w, y) ∈ RightPolytube (Fin m) × (ℝ³)^m` into `(ℂ⁴)^m` via `z_k = (i w_k, y_k)`. -/
def wickOfRightPolytube (m : ℕ) (w : Fin m → ℂ) (y : Fin m → Fin 3 → ℝ) :
    Fin m → (Fin 4 → ℂ) :=
  fun k => ![I * w k, (y k 0 : ℂ), (y k 1 : ℂ), (y k 2 : ℂ)]

lemma wickOfRightPolytube_mem_forwardTube {m : ℕ} {w : Fin m → ℂ}
    (hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ) :
    wickOfRightPolytube m w y ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
  have him : imVec (wickOfRightPolytube m w y k) = ![(w k).re, 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [imVec, wickOfRightPolytube]
  rw [him]
  exact ⟨by simp [hw k], by simp [minkowskiQuad]; exact sq_pos_of_pos (hw k)⟩

lemma wickOfRightPolytube_ofReal (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    wickOfRightPolytube m (fun j => (τ j : ℂ)) y = euclidWickOfDiff m (joinTimeSpace4D m τ y) := by
  ext k μ; fin_cases μ
  · simp [wickOfRightPolytube, euclidWickOfDiff, joinTimeSpace4D_apply_zero]
  · simpa [wickOfRightPolytube, euclidWickOfDiff] using congrArg (Complex.ofReal) (joinTimeSpace4D_apply_succ τ y k 0).symm
  · simpa [wickOfRightPolytube, euclidWickOfDiff] using congrArg (Complex.ofReal) (joinTimeSpace4D_apply_succ τ y k 1).symm
  · simpa [wickOfRightPolytube, euclidWickOfDiff] using congrArg (Complex.ofReal) (joinTimeSpace4D_apply_succ τ y k 2).symm

lemma wickOfRightPolytube_sub_imag (m : ℕ) (η t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    wickOfRightPolytube m (fun j => (η j : ℂ) - I * (t j : ℂ)) y =
      ofRealConfig (joinTimeSpace4D m t y) + I • ofRealConfig (fun j => ![η j, 0, 0, 0]) := by
  ext k μ; fin_cases μ
  · change I * ((η k : ℂ) - I * (t k : ℂ)) = (joinTimeSpace4D m t y k 0 : ℂ) + I * (η k : ℂ)
    rw [joinTimeSpace4D_apply_zero, mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
  · simpa [wickOfRightPolytube, ofRealConfig, ofRealVec] using
      congrArg Complex.ofReal (joinTimeSpace4D_apply_succ t y k 0).symm
  · simpa [wickOfRightPolytube, ofRealConfig, ofRealVec] using
      congrArg Complex.ofReal (joinTimeSpace4D_apply_succ t y k 1).symm
  · simpa [wickOfRightPolytube, ofRealConfig, ofRealVec] using
      congrArg Complex.ofReal (joinTimeSpace4D_apply_succ t y k 2).symm

/-- Linear part `w ↦ fun k => ![I * w k, 0, 0, 0]` of `wickOfRightPolytube` as a `ℂ`-CLM. -/
def wickTimeCLM (m : ℕ) : (Fin m → ℂ) →L[ℂ] (Fin m → (Fin 4 → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w k => ![I * w k, 0, 0, 0]
      map_add' := fun w₁ w₂ => by ext k μ; fin_cases μ <;> simp [mul_add]
      map_smul' := fun c w => by ext k μ; fin_cases μ <;> simp; ring }

lemma wickOfRightPolytube_eq_add (m : ℕ) (w : Fin m → ℂ) (y : Fin m → Fin 3 → ℝ) :
    wickOfRightPolytube m w y = wickTimeCLM m w + wickOfRightPolytube m 0 y := by
  ext k μ; fin_cases μ <;> simp [wickOfRightPolytube, wickTimeCLM]

lemma hasFDerivAt_wickOfRightPolytube (m : ℕ) (w : Fin m → ℂ) (y : Fin m → Fin 3 → ℝ) :
    HasFDerivAt (fun z => wickOfRightPolytube m z y) (wickTimeCLM m) w := by
  have heq : (fun z => wickOfRightPolytube m z y) = fun z => wickTimeCLM m z + wickOfRightPolytube m 0 y :=
    funext fun z => wickOfRightPolytube_eq_add m z y
  rw [heq]
  exact (wickTimeCLM m).hasFDerivAt.add_const _

lemma continuous_wickOfRightPolytube (m : ℕ) :
    Continuous (fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => wickOfRightPolytube m p.1 p.2) := by
  refine continuous_pi fun k => continuous_pi fun μ => ?_
  fin_cases μ <;> simp only [wickOfRightPolytube] <;> fun_prop

/-! ### Bump-Convolved Forward-Tube Kernel `bumpConvTube4D` -/

/-- Gevrey-bump-convolved forward-tube kernel with individual bump widths `ε_vec : Fin (m + 1) → ℝ`. -/
def bumpConvTube4D (E : OS1975SchwingerSystem4D) (m : ℕ)
    (ε_vec : Fin (m + 1) → ℝ) (hε_vec : ∀ k, 0 < ε_vec k)
    (w : Fin m → ℂ) (y : Fin m → Fin 3 → ℝ) : ℂ :=
  ∫ u : Fin (m + 1) → Momentum,
    (∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)) *
      tubeLaplace m (osWightmanDiff4D E m)
        (wickOfRightPolytube m
          (fun j => w j + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
          (fun j a => y j a + (u j.succ a.succ - u j.castSucc a.succ)))

def bumpSupportBox {m : ℕ} (ε_vec : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → Momentum) :=
  {u | ∀ k : Fin (m + 1), ‖u k‖ ≤ ε_vec k / 2}

lemma isCompact_bumpSupportBox {m : ℕ} (ε_vec : Fin (m + 1) → ℝ) :
    IsCompact (bumpSupportBox ε_vec) := by
  have heq : bumpSupportBox ε_vec = Set.univ.pi fun k : Fin (m + 1) => Metric.closedBall (0 : Momentum) (ε_vec k / 2) := by
    ext u; simp [bumpSupportBox, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun k => isCompact_closedBall 0 (ε_vec k / 2)

lemma prod_gevreyBump4D_eq_zero_of_notMem {m : ℕ} {ε_vec : Fin (m + 1) → ℝ}
    (hε_vec : ∀ k, 0 < ε_vec k) {u : Fin (m + 1) → Momentum} (hu : u ∉ bumpSupportBox ε_vec) :
    (∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)) = 0 := by
  simp only [bumpSupportBox, Set.mem_ofPred_eq, not_forall, not_le] at hu
  rcases hu with ⟨k, hk⟩
  exact Finset.prod_eq_zero (Finset.mem_univ k) (gevreyBump4D_eq_zero_of_norm_ge (hε_vec k) hk.le)

lemma bumpShift_nonneg {m : ℕ} {ε_vec : Fin (m + 1) → ℝ} {u : Fin (m + 1) → Momentum}
    (hu : u ∈ bumpSupportBox ε_vec) (j : Fin m) :
    0 ≤ (ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) := by
  have h1a : |u j.castSucc 0| ≤ ‖u j.castSucc‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.castSucc) 0
  have h2a : |u j.succ 0| ≤ ‖u j.succ‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.succ) 0
  have h1 : |u j.castSucc 0| ≤ ε_vec j.castSucc / 2 := h1a.trans (hu j.castSucc)
  have h2 : |u j.succ 0| ≤ ε_vec j.succ / 2 := h2a.trans (hu j.succ)
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

lemma integral_prod_gevreyBump4D {m : ℕ} (ε_vec : Fin (m + 1) → ℝ) (hε_vec : ∀ k, 0 < ε_vec k) :
    ∫ u : Fin (m + 1) → Momentum, (∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)) = 1 := by
  rw [volume_pi, integral_fintype_prod_eq_prod fun k (v : Momentum) => gevreyBump4D (ε_vec k) (hε_vec k) v]
  simp [gevreyBump4D_integral]

lemma prod_gevreyBump4D_eq_ofReal_nonneg {m : ℕ} (ε_vec : Fin (m + 1) → ℝ)
    (hε_vec : ∀ k, 0 < ε_vec k) (u : Fin (m + 1) → Momentum) :
    ∃ r : ℝ, 0 ≤ r ∧ (∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)) = (r : ℂ) := by
  refine ⟨∏ k : Fin (m + 1), ∏ μ : Fin 4, gevreyScaled1D (ε_vec k) (u k μ),
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun μ _ => gevreyScaled1D_nonneg (hε_vec k) _, ?_⟩
  push_cast; exact Finset.prod_congr rfl fun k _ => gevreyBump4D_apply (hε_vec k) (u k)

/-- Global `ℂ`-holomorphy of `w ↦ bumpConvTube4D E m ε_vec hε_vec w y` on `RightPolytube (Fin m)`. -/
theorem bumpConvTube4D_differentiableOn (E : OS1975SchwingerSystem4D) (m : ℕ)
    (ε_vec : Fin (m + 1) → ℝ) (hε_vec : ∀ k, 0 < ε_vec k) (y : Fin m → Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun w => bumpConvTube4D E m ε_vec hε_vec w y) (RightPolytube (Fin m)) := by
  intro w₀ hw₀
  have hRP_open : IsOpen (RightPolytube (Fin m)) := by
    rw [show RightPolytube (Fin m) = ⋂ j : Fin m, {w | 0 < (w j).re} by ext; simp [RightPolytube]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  obtain ⟨r, hr_pos, hball2⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall w₀ (2 * r) ⊆ RightPolytube (Fin m) := by
    obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.mp hRP_open w₀ hw₀
    exact ⟨r₀ / 3, by linarith, Metric.closedBall_subset_ball (by linarith) |>.trans hb⟩
  let K : Set (Fin (m + 1) → Momentum) := bumpSupportBox ε_vec
  have hK_comp : IsCompact K := isCompact_bumpSupportBox ε_vec
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  let b (u : Fin (m + 1) → Momentum) : ℂ := ∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)
  let Z (w : Fin m → ℂ) (u : Fin (m + 1) → Momentum) : Fin m → (Fin 4 → ℂ) :=
    wickOfRightPolytube m
      (fun j => w j + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
      (fun j a => y j a + (u j.succ a.succ - u j.castSucc a.succ))
  have hZ_cont : Continuous (fun p : (Fin m → ℂ) × (Fin (m + 1) → Momentum) => Z p.1 p.2) := by
    have h1 : Continuous (fun p : (Fin m → ℂ) × (Fin (m + 1) → Momentum) =>
        ((fun j : Fin m => p.1 j + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (p.2 j.succ 0 - p.2 j.castSucc 0) : ℝ) : ℂ)),
         (fun j (a : Fin 3) => y j a + (p.2 j.succ a.succ - p.2 j.castSucc a.succ)))) :=
      (continuous_pi fun j => by fun_prop).prodMk (continuous_pi fun j => continuous_pi fun a => by fun_prop)
    exact (continuous_wickOfRightPolytube m).comp h1
  have hZ_mem : ∀ p ∈ Metric.closedBall w₀ (2 * r) ×ˢ K, Z p.1 p.2 ∈ Spacetime.WightmanTube.ForwardTube m := by
    rintro ⟨w, u⟩ ⟨hw, hu⟩
    refine wickOfRightPolytube_mem_forwardTube (fun j => ?_) _
    have hre : (w j + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ)).re =
        (w j).re + ((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0)) := by simp
    rw [hre]; linarith [hball2 hw j, bumpShift_nonneg hu j]
  have hZ_fderiv (w : Fin m → ℂ) (u : Fin (m + 1) → Momentum) :
      HasFDerivAt (fun z => Z z u) (wickTimeCLM m) w := by
    have heq : (fun z => Z z u) = fun z => wickTimeCLM m z + Z 0 u := funext fun z => by
      ext k μ; fin_cases μ <;> simp [Z, wickOfRightPolytube, wickTimeCLM, mul_add]
    rw [heq]
    exact (wickTimeCLM m).hasFDerivAt.add_const _
  let F (w : Fin m → ℂ) (u : Fin (m + 1) → Momentum) : ℂ :=
    b u * tubeLaplace m (osWightmanDiff4D E m) (Z w u)
  let F' (w : Fin m → ℂ) (u : Fin (m + 1) → Momentum) : (Fin m → ℂ) →L[ℂ] ℂ :=
    if u ∈ K then b u • ((fderiv ℂ (tubeLaplace m (osWightmanDiff4D E m)) (Z w u)).comp (wickTimeCLM m)) else 0
  have hb_cont : Continuous b := continuous_finsetProd _ fun k _ => (gevreyBump4D (ε_vec k) (hε_vec k)).continuous.comp (continuous_apply k)
  have hF_cont_K : ContinuousOn (fun p : (Fin m → ℂ) × (Fin (m + 1) → Momentum) => F p.1 p.2)
      (Metric.closedBall w₀ (2 * r) ×ˢ K) :=
    (hb_cont.comp continuous_snd).continuousOn.mul
      ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp hZ_cont.continuousOn hZ_mem)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall w₀ (2 * r)).prod hK_comp).exists_bound_of_continuousOn hF_cont_K
  let M' : ℝ := max M 0
  have hF_fd (w : Fin m → ℂ) (hw : w ∈ Metric.closedBall w₀ (2 * r)) (u : Fin (m + 1) → Momentum) :
      HasFDerivAt (fun z => F z u) (F' w u) w := by
    dsimp only [F, F']
    by_cases hu : u ∈ K
    · rw [if_pos hu]
      have hT_da : DifferentiableAt ℂ (tubeLaplace m (osWightmanDiff4D E m)) (Z w u) :=
        (differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).differentiableAt
          ((isOpen_forwardTube m).mem_nhds (hZ_mem (w, u) ⟨hw, hu⟩))
      have hcomp := hT_da.hasFDerivAt.comp w (hZ_fderiv w u)
      exact (hcomp.const_smul (b u)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    · rw [if_neg hu]
      have hb0 : b u = 0 := prod_gevreyBump4D_eq_zero_of_notMem hε_vec hu
      have hconst : (fun z => b u * tubeLaplace m (osWightmanDiff4D E m) (Z z u)) = fun _ => (0 : ℂ) :=
        funext fun _ => by rw [hb0, zero_mul]
      rw [hconst]; exact hasFDerivAt_const (0 : ℂ) w
  have hF_meas (w : Fin m → ℂ) (hw : w ∈ Metric.closedBall w₀ (2 * r)) : AEStronglyMeasurable (F w) volume := by
    have hcont : ContinuousOn (F w) K :=
      (hF_cont_K.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => ⟨hw, hu⟩).congr fun _ _ => rfl
    have hind : F w = K.indicator (F w) := funext fun u => by
      by_cases hu : u ∈ K
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; dsimp only [F, b]
        rw [prod_gevreyBump4D_eq_zero_of_notMem hε_vec hu, zero_mul]
    rw [hind]; exact (aestronglyMeasurable_indicator_iff hK_meas).mpr (hcont.aestronglyMeasurable hK_meas)
  have hF_int0 : Integrable (F w₀) volume := by
    exact ((integrableOn_const (C := M') (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas).mono'
      (hF_meas w₀ (Metric.mem_closedBall_self (by positivity))) (ae_of_all _ fun u => by
        by_cases hu : u ∈ K
        · rw [Set.indicator_of_mem hu]; exact (hM (w₀, u) ⟨Metric.mem_closedBall_self (by positivity), hu⟩).trans (le_max_left M 0)
        · rw [Set.indicator_of_notMem hu]; dsimp only [F, b]
          rw [prod_gevreyBump4D_eq_zero_of_notMem hε_vec hu, zero_mul, norm_zero])
  have hF'_meas0 : AEStronglyMeasurable (F' w₀) volume := by
    have hev_eq (u : Fin (m + 1) → Momentum) :
        F' w₀ u = ∑ j : Fin m, (F' w₀ u (Pi.single j (1 : ℂ))) • (ContinuousLinearMap.proj (R := ℂ) j) := by
      ext v
      have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum, _root_.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    have hcomp_meas (j : Fin m) : AEStronglyMeasurable (fun u => F' w₀ u (Pi.single j (1 : ℂ))) volume := by
      let δ_n (n : ℕ) : ℝ := r / ((n : ℝ) + 1)
      let seq (n : ℕ) (u : Fin (m + 1) → Momentum) : ℂ :=
        ((δ_n n : ℂ)⁻¹) * (F (w₀ + (δ_n n : ℂ) • Pi.single j (1 : ℂ)) u - F w₀ u)
      have hseq_meas (n : ℕ) : AEStronglyMeasurable (seq n) volume := by
        have hw_mem : w₀ + (δ_n n : ℂ) • Pi.single j (1 : ℂ) ∈ Metric.closedBall w₀ (2 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ δ_n n)]
          have hp1 : ‖(Pi.single j (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 :=
            (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by by_cases hk : k = j <;> simp [hk]
          have hδ_nn : 0 ≤ δ_n n := by positivity
          have hδ_le : δ_n n ≤ r := div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [norm_nonneg (Pi.single j (1 : ℂ) : Fin m → ℂ)]
        exact aestronglyMeasurable_const.mul ((hF_meas _ hw_mem).sub (hF_meas w₀ (Metric.mem_closedBall_self (by positivity))))
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun u => ?_)
      have hhd : HasDerivAt (fun ζ : ℂ => F (w₀ + ζ • Pi.single j (1 : ℂ)) u) (F' w₀ u (Pi.single j (1 : ℂ))) 0 := by
        have hlin : HasDerivAt (fun ζ : ℂ => w₀ + ζ • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ)) 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single j (1 : ℂ))).const_add w₀
        have hfd0 : HasFDerivAt (fun z => F z u) (F' w₀ u) (w₀ + (0 : ℂ) • Pi.single j (1 : ℂ)) := by
          simpa using hF_fd w₀ (Metric.mem_closedBall_self (by positivity)) u
        exact hfd0.comp_hasDerivAt 0 hlin
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhd
      have hδ_lim : Tendsto (fun n : ℕ => (δ_n n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity)⟩
        have h0 : Tendsto δ_n atTop (𝓝 (0 : ℝ)) := by
          simpa [δ_n, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
        have h1 : Tendsto (fun n : ℕ => (δ_n n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa using h1
      have hcomp := hslope.comp hδ_lim
      exact hcomp.congr fun n => by simp [seq, smul_eq_mul]
    exact (Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
      (hcomp_meas j).smul aestronglyMeasurable_const).congr (ae_of_all _ fun u => by
        simpa [Finset.sum_apply] using (hev_eq u).symm)
  have hbound_int : Integrable (K.indicator fun _ : Fin (m + 1) → Momentum => M' / r) volume :=
    (integrableOn_const (C := M' / r) (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := F) (F' := F')
    (bound := K.indicator fun _ => M' / r) (x₀ := w₀) (s := Metric.ball w₀ r) (Metric.ball_mem_nhds w₀ hr_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hr_pos) fun w hw =>
      hF_meas w ((Metric.closedBall_subset_closedBall (by linarith)) (Metric.ball_subset_closedBall hw)))
    hF_int0 hF'_meas0
    (ae_of_all _ fun u w hw => by
      by_cases hu : u ∈ K
      · rw [Set.indicator_of_mem hu]
        refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_max_right M 0) hr_pos.le) fun v => ?_
        by_cases hv : v = 0
        · simp [hv]
        · let v1 : Fin m → ℂ := ((‖v‖ : ℂ)⁻¹) • v
          have hv1_norm : ‖v1‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
          let γ (ζ : ℂ) : Fin m → ℂ := w + ζ • v1
          have hγ_mem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, γ ζ ∈ Metric.closedBall w₀ (2 * r) := fun ζ hζ => by
            rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
            rw [sub_zero] at hζ
            have hw' : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have htri : ‖w + ζ • v1 - w₀‖ ≤ ‖w - w₀‖ + ‖ζ • v1‖ := by
              simpa [add_sub_right_comm] using norm_add_le (w - w₀) (ζ • v1)
            rw [norm_smul, hv1_norm, mul_one] at htri; linarith
          have hdiff_cl : DifferentiableOn ℂ (fun ζ : ℂ => F (γ ζ) u) (Metric.closedBall 0 r) := fun ζ hζ => by
            have hlin : HasDerivAt γ v1 ζ := by
              simpa only [one_smul] using ((hasDerivAt_id' ζ).smul_const v1).const_add w
            exact ((hF_fd (γ ζ) (hγ_mem ζ hζ) u).comp_hasDerivAt ζ hlin).differentiableAt.differentiableWithinAt
          have hdiff_γ : DiffContOnCl ℂ (fun ζ : ℂ => F (γ ζ) u) (Metric.ball 0 r) :=
            ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
              by rw [closure_ball (0 : ℂ) hr_pos.ne']; exact hdiff_cl.continuousOn⟩
          have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_γ fun ζ hζ =>
            (hM (γ ζ, u) ⟨hγ_mem ζ (Metric.sphere_subset_closedBall hζ), hu⟩).trans (le_max_left M 0)
          have hderiv0 : deriv (fun ζ : ℂ => F (γ ζ) u) 0 = F' w u v1 := by
            have hlin : HasDerivAt γ v1 0 := by
              simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v1).const_add w
            have hhd := (hF_fd (γ 0) (hγ_mem 0 (Metric.mem_closedBall_self hr_pos.le)) u).comp_hasDerivAt 0 hlin
            simpa only [Function.comp_def, γ, zero_smul, add_zero] using hhd.deriv
          rw [hderiv0] at hcauchy
          have hscale : F' w u v = (‖v‖ : ℂ) * F' w u v1 := by
            have hv_eq : v = (‖v‖ : ℂ) • v1 := by
              simp [v1, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]
            conv_lhs => rw [hv_eq]
            rw [map_smul, smul_eq_mul]
          rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
          exact mul_le_mul_of_nonneg_right hcauchy (norm_nonneg v)
      · rw [Set.indicator_of_notMem hu]; dsimp only [F']; rw [if_neg hu, norm_zero])
    hbound_int
    (ae_of_all _ fun u w hw =>
      hF_fd w ((Metric.closedBall_subset_closedBall (by linarith)) (Metric.ball_subset_closedBall hw)) u)
  exact hfd.differentiableAt.differentiableWithinAt

/-! ### Antilinear Holomorphy Helper -/

/-- If `g : (Fin d → ℂ) → H` is `ℂ`-differentiable on a conjugation-invariant open set `U`, then
`z ↦ ⟪g (fun j => star (z j)), v⟫_ℂ` is `ℂ`-differentiable on `U`. -/
theorem differentiableOn_inner_comp_star {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : (Fin d → ℂ) → H} {U : Set (Fin d → ℂ)}
    (hU_conj : ∀ z ∈ U, (fun j => star (z j)) ∈ U)
    (hg : DifferentiableOn ℂ g U) (hU_open : IsOpen U) (v : H) :
    DifferentiableOn ℂ (fun z => ⟪g (fun j => star (z j)), v⟫_ℂ) U := by
  intro z hz
  have hgz : DifferentiableAt ℂ g (fun j => star (z j)) :=
    hg.differentiableAt (hU_open.mem_nhds (hU_conj z hz))
  obtain ⟨L, hL⟩ := hgz
  let J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) j)
  have hJ_apply (w : Fin d → ℂ) : J w = fun j => star (w j) := rfl
  let A_R : H →L[ℝ] ℂ :=
    { toFun := fun u => ⟪u, v⟫_ℂ
      map_add' := fun u₁ u₂ => inner_add_left u₁ u₂ v
      map_smul' := fun r u => by
        have h1 : r • u = (r : ℂ) • u := (Complex.coe_smul r u).symm
        change ⟪r • u, v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ
        rw [h1, inner_smul_left]; simp
      cont := (Continuous.inner continuous_id continuous_const) }
  let L_C : (Fin d → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h => ⟪L (J h), v⟫_ℂ
        map_add' := fun h₁ h₂ => by rw [map_add, map_add, inner_add_left]
        map_smul' := fun c h => by
          have hJc : J (c • h) = (star c) • J h := funext fun j => by
            change star (c * h j) = star c * star (h j); simp
          rw [hJc, map_smul, inner_smul_left]; simp }
  have hfd_R : HasFDerivAt (fun w => ⟪g (fun j => star (w j)), v⟫_ℂ) (L_C.restrictScalars ℝ) z := by
    have h1 := (A_R.hasFDerivAt.comp (J z) (hL.restrictScalars ℝ)).comp z J.hasFDerivAt
    have hEq : (A_R.comp (L.restrictScalars ℝ)).comp J = L_C.restrictScalars ℝ := by
      ext h; rfl
    rw [hEq] at h1
    exact h1
  have hfd_C : HasFDerivAt (fun w => ⟪g (fun j => star (w j)), v⟫_ℂ) L_C z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd_R ⊢
    exact hfd_R
  exact hfd_C.differentiableAt.differentiableWithinAt

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
