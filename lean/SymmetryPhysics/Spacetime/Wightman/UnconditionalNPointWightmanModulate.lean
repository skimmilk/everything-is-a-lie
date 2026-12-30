/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanExpDeriv

/-!
# Modulated Schwartz Functions, Polynomial Integrability, and Dyadic Box Partitions

Provides the modulated Schwartz family and uniform box-partition geometry needed for the
tempered Schwartz–Fourier pairing theorem:

1. **Modulated Schwartz Family (`modulateSchwartz`, `seminorm_modulateSchwartz_le`,
   `continuous_apply_modulateSchwartz`):** `p ↦ exp (i ∑ p_k · x_k) * A p` with polynomial
   seminorm growth and continuous pairing against any tempered functional `T_hat`.
2. **Flat Isometric Coordinates & Polynomial Integrability (`flatRealLIE`,
   `measurePreserving_flatRealLIE`, `schwartz_config_integrable_pow_mul`):** Measure-preserving
   isometry `(Fin m → Momentum) ≃ₗᵢ[ℝ] (Fin (m * 4) → ℝ)` and integrability of `‖x‖^r * ‖φ x‖`.
3. **Uniform Box Cell Partition (`gridBox`, `gridCBox`, `gridCorner`, `gridCell`):** Exact
   pairwise-disjoint measurable subdivision of `[-M, M)^{4m}` into `(2 M N)^{4m}` cells of side
   `1 / N`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal Classical

noncomputable section

/-! ### Section 1: Modulated Schwartz Functions -/

private lemma hasTemperateGrowth_cexp_realPhase {m : ℕ} (x : Fin m → Momentum) :
    Function.HasTemperateGrowth fun p : Fin m → Momentum =>
      Complex.exp (phaseCLM (ofRealConfig x) p) := by
  refine ⟨contDiff_cexp_real.comp (phaseCLM (ofRealConfig x)).contDiff, fun n =>
    ⟨0, ‖phaseCLM (ofRealConfig x)‖ ^ n, fun p => ?_⟩⟩
  rw [pow_zero, mul_one]
  exact (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM (ofRealConfig x)) n p).trans
    (by rw [norm_cexp_realPhase, mul_one])

/-- Modulation `p ↦ exp (i ∑ p_k · x_k) * A p` as a `SchwartzConfig m`. -/
def modulateSchwartz {m : ℕ} (A : SchwartzConfig m) (x : Fin m → Momentum) : SchwartzConfig m :=
  SchwartzMap.smulLeftCLM ℂ (fun p => Complex.exp (phaseCLM (ofRealConfig x) p)) A

lemma modulateSchwartz_apply {m : ℕ} (A : SchwartzConfig m) (x p : Fin m → Momentum) :
    modulateSchwartz A x p = Complex.exp (phaseCLM (ofRealConfig x) p) * A p := by
  unfold modulateSchwartz
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cexp_realPhase x), smul_eq_mul]

lemma seminorm_modulateSchwartz_le {m : ℕ} (A : SchwartzConfig m) (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → Momentum,
      SchwartzMap.seminorm ℂ K N (modulateSchwartz A x) ≤ C * (1 + ‖x‖) ^ N := by
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (4 * (m : ℝ) + 1) ^ (N - i) *
      SchwartzMap.seminorm ℂ K i A,
    Finset.sum_nonneg fun _ _ => by positivity, fun x => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
  rw [show (⇑(modulateSchwartz A x) : (Fin m → Momentum) → ℂ) =
      fun q => A q * Complex.exp (phaseCLM (ofRealConfig x) q) from
      funext fun q => by rw [modulateSchwartz_apply, mul_comm]]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A.smooth ⊤)
    (contDiff_cexp_real.comp (phaseCLM (ofRealConfig x)).contDiff) p (n := N)
    (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
  have hL : ‖phaseCLM (ofRealConfig x)‖ ≤ (4 * (m : ℝ) + 1) * (1 + ‖x‖) := by
    have := norm_phaseCLM_ofRealConfig_le x; nlinarith [norm_nonneg x]
  have hexp_d : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM (ofRealConfig x) q)) p‖ ≤
      (4 * (m : ℝ) + 1) ^ (N - i) * (1 + ‖x‖) ^ N := by
    refine (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM (ofRealConfig x)) (N - i) p).trans ?_
    rw [norm_cexp_realPhase, mul_one]
    refine (pow_le_pow_left₀ (norm_nonneg _) hL (N - i)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (Nat.sub_le N i)) (by positivity)
  calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ *
        ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM (ofRealConfig x) q)) p‖)
      = (N.choose i : ℝ) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i A p‖) *
        ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM (ofRealConfig x) q)) p‖ := by ring
    _ ≤ (N.choose i : ℝ) * SchwartzMap.seminorm ℂ K i A *
        ((4 * (m : ℝ) + 1) ^ (N - i) * (1 + ‖x‖) ^ N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K i A p) (Nat.cast_nonneg _))
          hexp_d (norm_nonneg _) (by positivity)
    _ = (N.choose i : ℝ) * (4 * (m : ℝ) + 1) ^ (N - i) * SchwartzMap.seminorm ℂ K i A * (1 + ‖x‖) ^ N := by ring

lemma continuous_apply_modulateSchwartz {m : ℕ} (T_hat : SchwartzConfig m →L[ℂ] ℂ)
    (A : SchwartzConfig m) : Continuous fun x : Fin m → Momentum => T_hat (modulateSchwartz A x) := by
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  have hT_sum (ψ : SchwartzConfig m) : ‖T_hat ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
    refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  rw [Metric.continuous_iff]; intro x₀ ε hε
  have hsem (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin m → Momentum, ‖x - x₀‖ ≤ 1 →
      SchwartzMap.seminorm ℂ K N (modulateSchwartz A x - modulateSchwartz A x₀) ≤ B * ‖x - x₀‖ := by
    let M : ℝ := 4 * (m : ℝ) * (‖x₀‖ + 1) + 1
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (M ^ (N - i) * SchwartzMap.seminorm ℂ (K + 1) i A +
          ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * SchwartzMap.seminorm ℂ K i A) * (4 * (m : ℝ) + 1),
      Finset.sum_nonneg fun _ _ => by positivity, fun x hx => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
    rw [show (⇑(modulateSchwartz A x - modulateSchwartz A x₀) : (Fin m → Momentum) → ℂ) =
        fun q => A q * (Complex.exp (phaseCLM (ofRealConfig x) q) - Complex.exp (phaseCLM (ofRealConfig x₀) q)) from
        funext fun q => by change modulateSchwartz A x q - modulateSchwartz A x₀ q = _; rw [modulateSchwartz_apply, modulateSchwartz_apply]; ring]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A.smooth ⊤)
      ((contDiff_cexp_real.comp (phaseCLM (ofRealConfig x)).contDiff).sub
        (contDiff_cexp_real.comp (phaseCLM (ofRealConfig x₀)).contDiff)) p (n := N)
      (WithTop.coe_le_coe.mpr le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (((1 - t : ℝ) : ℂ) * phaseCLM (ofRealConfig x₀) p +
          (t : ℂ) * phaseCLM (ofRealConfig x) p).re ≤ 0 := fun t _ => by
      have hre (y : Fin m → Momentum) : (phaseCLM (ofRealConfig y) p).re = 0 := by
        rw [phaseCLM_apply]; simp [minkowskiBilinC, ofRealConfig, ofRealVec]
      simp [Complex.add_re, Complex.mul_re, hre]
    have hdiff := norm_iteratedFDeriv_cexp_sub_le (N - i) (p := p) (R := 0) hseg
    rw [Real.exp_zero, mul_one] at hdiff
    have hLmax : max ‖phaseCLM (ofRealConfig x)‖ ‖phaseCLM (ofRealConfig x₀)‖ ≤ M := max_le
      ((norm_phaseCLM_ofRealConfig_le x).trans (by
        have : ‖x‖ ≤ ‖x₀‖ + 1 := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ ‖x₀‖ + 1 := by linarith
        dsimp only [M]; nlinarith))
      ((norm_phaseCLM_ofRealConfig_le x₀).trans (by dsimp only [M]; nlinarith [norm_nonneg x₀]))
    have hLdiff : ‖phaseCLM (ofRealConfig x) - phaseCLM (ofRealConfig x₀)‖ ≤ (4 * (m : ℝ) + 1) * ‖x - x₀‖ := by
      rw [phaseCLM_ofRealConfig_sub]; exact (norm_phaseCLM_ofRealConfig_le (x - x₀)).trans (by nlinarith [norm_nonneg (x - x₀)])
    have hdiff2 : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM (ofRealConfig x) q) -
          Complex.exp (phaseCLM (ofRealConfig x₀) q)) p‖ ≤
        (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * ((4 * (m : ℝ) + 1) * ‖x - x₀‖) :=
      hdiff.trans (mul_le_mul (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLmax _) (norm_nonneg p))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLmax _) (Nat.cast_nonneg _)))
        hLdiff (norm_nonneg _) (by positivity))
    calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ *
          ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM (ofRealConfig x) q) -
            Complex.exp (phaseCLM (ofRealConfig x₀) q)) p‖)
        ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ *
          ((M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * ((4 * (m : ℝ) + 1) * ‖x - x₀‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff2 (by positivity)) (pow_nonneg (norm_nonneg p) K)
      _ = (N.choose i : ℝ) * (M ^ (N - i) * (‖p‖ ^ (K + 1) * ‖iteratedFDeriv ℝ i A p‖) +
            ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i A p‖)) *
            (4 * (m : ℝ) + 1) * ‖x - x₀‖ := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 1) i A p) (by positivity))
              (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K i A p) (by positivity)))
            (Nat.cast_nonneg _)) (by positivity)) (norm_nonneg _)
  choose B hB_nn hB using hsem
  let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B kn.1 kn.2
  have hB_tot_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hB_nn kn.1 kn.2)
  refine ⟨min 1 (ε / (B_tot + 1)), lt_min zero_lt_one (by positivity), fun x hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢; rw [← map_sub]
  have hbd := (hT_sum _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun kn _ => hB kn.1 kn.2 x (hx.trans_le (min_le_left _ _)).le) C_T.coe_nonneg)
  rw [← Finset.sum_mul, ← mul_assoc] at hbd
  have hlt := (lt_div_iff₀ (by positivity : 0 < B_tot + 1)).mp (hx.trans_le (min_le_right _ _))
  calc ‖T_hat (modulateSchwartz A x - modulateSchwartz A x₀)‖ ≤ B_tot * ‖x - x₀‖ := hbd
    _ < ε := by nlinarith [norm_nonneg (x - x₀)]

/-! ### Section 2: Flat Coordinates, Polynomial Integrability, and Box Partition -/

/-- Measure-preserving linear isometry `(Fin m → Momentum) ≃ₗᵢ[ℝ] (Fin (m * 4) → ℝ)`. -/
def flatRealLIE (m : ℕ) : (Fin m → Momentum) ≃ₗᵢ[ℝ] (Fin (m * 4) → ℝ) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun y k μ := y (finProdFinEquiv (k, μ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext k μ; simp
  right_inv y := by funext i; simpa using congr_arg y (finProdFinEquiv.apply_symm_apply i)
  norm_map' x := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
      (norm_le_pi_norm (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2).trans (norm_le_pi_norm x _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => by
        simpa using norm_le_pi_norm (fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
          (finProdFinEquiv (k, μ)))

lemma measurePreserving_flatRealLIE (m : ℕ) :
    MeasurePreserving (flatRealLIE m) (volume : Measure (Fin m → Momentum)) volume := by
  have hmeas : Measurable (flatRealLIE m) := (flatRealLIE m).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (flatRealLIE m) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k : Fin m => Set.univ.pi fun μ : Fin 4 => s (finProdFinEquiv (k, μ)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, flatRealLIE, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h k μ => by simpa using h (finProdFinEquiv (k, μ)),
      fun h i => by
        have h1 := h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h1⟩
  rw [hpre, volume_pi, Measure.pi_pi]
  calc ∏ k : Fin m, volume (Set.univ.pi fun μ : Fin 4 => s (finProdFinEquiv (k, μ)))
      = ∏ k : Fin m, ∏ μ : Fin 4, volume (s (finProdFinEquiv (k, μ))) :=
          Finset.prod_congr rfl fun _ _ => by rw [volume_pi, Measure.pi_pi]
    _ = ∏ p : Fin m × Fin 4, volume (s (finProdFinEquiv p)) :=
          (Fintype.prod_prod_type (fun p : Fin m × Fin 4 => volume (s (finProdFinEquiv p)))).symm
    _ = ∏ i : Fin (m * 4), volume (s i) := Equiv.prod_comp finProdFinEquiv (fun i => volume (s i))

lemma schwartz_config_integrable_pow_mul {m : ℕ} (φ : SchwartzConfig m) (r : ℕ) :
    Integrable (fun x : Fin m → Momentum => ‖x‖ ^ r * ‖φ x‖) volume := by
  obtain ⟨C₀, hC₀⟩ := φ.decay' r 0
  obtain ⟨C₁, hC₁⟩ := φ.decay' (r + 8 * m) 0
  let C : ℝ := ((m + 1 : ℝ) ^ (8 * m)) * (max C₀ 0 + max C₁ 0)
  refine ((integrable_inv_poly_volume m).const_mul C).mono'
    ((continuous_norm.pow r).mul φ.continuous.norm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hS : 0 ≤ ∑ k : Fin m, ‖x k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpos : 0 < (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) := pow_pos (by linarith) (8 * m)
  have h0 : ‖x‖ ^ r * ‖φ x‖ ≤ max C₀ 0 := by
    have h := hC₀ x; rw [norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  have h1 : ‖x‖ ^ (8 * m) * (‖x‖ ^ r * ‖φ x‖) ≤ max C₁ 0 := by
    have h := hC₁ x; rw [norm_iteratedFDeriv_zero, pow_add] at h
    calc ‖x‖ ^ (8 * m) * (‖x‖ ^ r * ‖φ x‖) = ‖x‖ ^ r * ‖x‖ ^ (8 * m) * ‖φ x‖ := by ring
      _ ≤ max C₁ 0 := h.trans (le_max_left _ _)
  have hsum_le : ∑ k : Fin m, ‖x k‖ ≤ (m : ℝ) * ‖x‖ :=
    (Finset.sum_le_sum fun k _ => norm_le_pi_norm x k).trans_eq (by simp)
  have hbase : 1 + ∑ k : Fin m, ‖x k‖ ≤ (m + 1 : ℝ) * max 1 ‖x‖ := by
    have ha : 1 ≤ max 1 ‖x‖ := le_max_left _ _
    have hb : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    nlinarith
  have hmax_pow : (max 1 ‖x‖) ^ (8 * m) ≤ 1 + ‖x‖ ^ (8 * m) := by
    rcases le_total ‖x‖ 1 with hle | hge
    · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg x) (8 * m)]
    · rw [max_eq_right hge]; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hle_lhs : (‖x‖ ^ r * ‖φ x‖) * (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) ≤ C := by
    calc (‖x‖ ^ r * ‖φ x‖) * (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m)
        ≤ (‖x‖ ^ r * ‖φ x‖) * ((m + 1 : ℝ) * max 1 ‖x‖) ^ (8 * m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase _) (by positivity)
      _ = (m + 1 : ℝ) ^ (8 * m) * ((max 1 ‖x‖) ^ (8 * m) * (‖x‖ ^ r * ‖φ x‖)) := by rw [mul_pow]; ring
      _ ≤ (m + 1 : ℝ) ^ (8 * m) * ((1 + ‖x‖ ^ (8 * m)) * (‖x‖ ^ r * ‖φ x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax_pow (by positivity)) (by positivity)
      _ = (m + 1 : ℝ) ^ (8 * m) * (‖x‖ ^ r * ‖φ x‖ + ‖x‖ ^ (8 * m) * (‖x‖ ^ r * ‖φ x‖)) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
  exact (le_div_iff₀ hpos).mpr hle_lhs |>.trans_eq (by rw [div_eq_mul_inv])

def gridBox (m M : ℕ) : Set (Fin m → Momentum) :=
  (flatRealLIE m) ⁻¹' Set.univ.pi (fun _ : Fin (m * 4) => Set.Ico (-(M : ℝ)) (M : ℝ))

def gridCBox (m M : ℕ) : Set (Fin m → Momentum) :=
  (flatRealLIE m) ⁻¹' Set.univ.pi (fun _ : Fin (m * 4) => Set.Icc (-(M : ℝ)) (M : ℝ))

def gridCorner (m M N : ℕ) (α : Fin (m * 4) → Fin (2 * M * N)) : Fin m → Momentum :=
  (flatRealLIE m).symm (fun i => -(M : ℝ) + ((α i : ℕ) : ℝ) / (N : ℝ))

def gridCell (m M N : ℕ) (α : Fin (m * 4) → Fin (2 * M * N)) : Set (Fin m → Momentum) :=
  (flatRealLIE m) ⁻¹' Set.univ.pi (fun i => Set.Ico (-(M : ℝ) + ((α i : ℕ) : ℝ) / (N : ℝ))
    (-(M : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)))

lemma measurableSet_gridBox (m M : ℕ) : MeasurableSet (gridBox m M) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (flatRealLIE m).continuous.measurable

lemma isCompact_gridCBox (m M : ℕ) : IsCompact (gridCBox m M) := by
  have heq : gridCBox m M = (flatRealLIE m).symm '' Set.univ.pi (fun _ : Fin (m * 4) => Set.Icc (-(M : ℝ)) (M : ℝ)) := by
    ext x; simp only [gridCBox, Set.mem_preimage, Set.mem_image]
    exact ⟨fun h => ⟨flatRealLIE m x, h, (flatRealLIE m).symm_apply_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [heq]; exact (isCompact_univ_pi fun _ => isCompact_Icc).image (flatRealLIE m).symm.continuous

lemma gridBox_subset_gridCBox (m M : ℕ) : gridBox m M ⊆ gridCBox m M :=
  fun _ hx i _ => ⟨(hx i trivial).1, (hx i trivial).2.le⟩

lemma measurableSet_gridCell (m M N : ℕ) (α : Fin (m * 4) → Fin (2 * M * N)) :
    MeasurableSet (gridCell m M N α) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (flatRealLIE m).continuous.measurable

lemma volume_gridCell (m M N : ℕ) (α : Fin (m * 4) → Fin (2 * M * N)) :
    volume (gridCell m M N α) = ENNReal.ofReal ((1 / (N : ℝ)) ^ (m * 4)) := by
  have hmp := measurePreserving_flatRealLIE m
  have hmeas_pi : MeasurableSet (Set.univ.pi fun i : Fin (m * 4) =>
      Set.Ico (-(M : ℝ) + ((α i : ℕ) : ℝ) / (N : ℝ)) (-(M : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  change volume ((flatRealLIE m) ⁻¹' _) = _
  rw [← Measure.map_apply (flatRealLIE m).continuous.measurable hmeas_pi, hmp.map_eq, volume_pi, Measure.pi_pi]
  have h1 (i : Fin (m * 4)) : volume (Set.Ico (-(M : ℝ) + ((α i : ℕ) : ℝ) / (N : ℝ))
      (-(M : ℝ) + (((α i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [Real.volume_Ico]; congr 1; push_cast; ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [ENNReal.ofReal_pow (by positivity)]

lemma volume_real_gridCell (m M N : ℕ) (α : Fin (m * 4) → Fin (2 * M * N)) :
    volume.real (gridCell m M N α) = (1 / (N : ℝ)) ^ (m * 4) := by
  rw [Measure.real_def, volume_gridCell, ENNReal.toReal_ofReal (by positivity)]

lemma iUnion_gridCell (m M N : ℕ) (hN : 1 ≤ N) :
    (⋃ α ∈ (Finset.univ : Finset (Fin (m * 4) → Fin (2 * M * N))), gridCell m M N α) = gridBox m M := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, gridCell, gridBox,
    Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · rintro ⟨α, hα⟩ i
    have hle : (((α i : ℕ) + 1 : ℕ) : ℝ) ≤ (2 * M * N : ℝ) := by exact_mod_cast (α i).isLt
    have : (((α i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (M : ℝ) := (div_le_iff₀ hNpos).mpr (by push_cast at hle ⊢; linarith)
    exact ⟨by linarith [(hα i).1, div_nonneg (Nat.cast_nonneg (α i : ℕ)) hNpos.le], by linarith [(hα i).2]⟩
  · intro hx
    have hidx (i : Fin (m * 4)) : ∃ k : Fin (2 * M * N),
        -(M : ℝ) + (k : ℝ) / (N : ℝ) ≤ flatRealLIE m x i ∧
        flatRealLIE m x i < -(M : ℝ) + ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      set t : ℝ := (flatRealLIE m x i + (M : ℝ)) * (N : ℝ)
      have ht0 : 0 ≤ t := mul_nonneg (by linarith [(hx i).1]) hNpos.le
      have htP : t < ((2 * M * N : ℕ) : ℝ) := by dsimp only [t]; push_cast; nlinarith [(hx i).2]
      refine ⟨⟨Nat.floor t, (Nat.floor_lt ht0).mpr htP⟩, ?_, ?_⟩
      · have hfl : (Nat.floor t : ℝ) / (N : ℝ) ≤ flatRealLIE m x i + (M : ℝ) :=
          (div_le_iff₀ hNpos).mpr (Nat.floor_le ht0)
        linarith
      · have hfl : flatRealLIE m x i + (M : ℝ) < ((Nat.floor t : ℝ) + 1) / (N : ℝ) :=
          (lt_div_iff₀ hNpos).mpr (Nat.lt_floor_add_one t)
        push_cast; linarith
    choose α hα using hidx; exact ⟨α, fun i => hα i⟩

lemma pairwiseDisjoint_gridCell (m M N : ℕ) (hN : 1 ≤ N) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m * 4) → Fin (2 * M * N)))) (gridCell m M N) := by
  intro α _ β _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hxα hxβ; apply hne; funext i
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt1 : ((α i : ℕ) : ℝ) < (((β i : ℕ) + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right hNpos).mp (by linarith [(hxα i trivial).1, (hxβ i trivial).2])
  have hlt2 : ((β i : ℕ) : ℝ) < (((α i : ℕ) + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right hNpos).mp (by linarith [(hxβ i trivial).1, (hxα i trivial).2])
  have hn1 : (α i : ℕ) < (β i : ℕ) + 1 := by exact_mod_cast hlt1
  have hn2 : (β i : ℕ) < (α i : ℕ) + 1 := by exact_mod_cast hlt2
  exact Fin.ext (by omega)

lemma norm_sub_gridCorner_le {m M N : ℕ} (α : Fin (m * 4) → Fin (2 * M * N))
    {x : Fin m → Momentum} (hx : x ∈ gridCell m M N α) :
    ‖x - gridCorner m M N α‖ ≤ 1 / (N : ℝ) := by
  rw [← (flatRealLIE m).norm_map, map_sub, gridCorner, (flatRealLIE m).apply_symm_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := hx i trivial; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hstep : (((α i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) - ((α i : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
  have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  exact ⟨by linarith [hi.1, hinv_nn], by linarith [hi.2, hstep]⟩

lemma gridCorner_mem_gridCBox {m M N : ℕ} (hN : 1 ≤ N) (α : Fin (m * 4) → Fin (2 * M * N)) :
    gridCorner m M N α ∈ gridCBox m M := fun i _ => by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hle : ((α i : ℕ) : ℝ) ≤ (2 * M * N : ℝ) := by exact_mod_cast (α i).isLt.le
  simp only [gridCorner, (flatRealLIE m).apply_symm_apply, Set.mem_Icc]
  exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α i : ℕ)) hNpos.le],
    by linarith [(div_le_iff₀ hNpos).mpr hle]⟩

lemma gridCell_subset_gridCBox {m M N : ℕ} (hN : 1 ≤ N) (α : Fin (m * 4) → Fin (2 * M * N)) :
    gridCell m M N α ⊆ gridCBox m M := fun _x hx =>
  gridBox_subset_gridCBox m M (iUnion_gridCell m M N hN ▸ Set.mem_biUnion (Finset.mem_univ α) hx)

lemma card_grid_mul_cellVol (m M N : ℕ) (hN : 1 ≤ N) :
    ((Finset.univ : Finset (Fin (m * 4) → Fin (2 * M * N))).card : ℝ) * (1 / (N : ℝ)) ^ (m * 4) =
      (2 * (M : ℝ)) ^ (m * 4) := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0)).ne'
  push_cast; rw [← mul_pow]; congr 1; field_simp [hNne]

end
end SymmetryPhysics.Spacetime.Wightman
