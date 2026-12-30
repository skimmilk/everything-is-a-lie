/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.MultiPeriodicFourier
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanFourier

/-!
# Periodic-Box Fourier Expansion and Algebraic Tensor-Product Density on `SchwartzConfig n`

Combines the 4D smooth lattice partition of unity (`PeriodicPartition4D`) with multidimensional
periodic Fourier inversion (`MultiPeriodicFourier`) to prove:

1. **Box Fourier Coefficients & Factorization (`boxFourierCoeff`, `boxFourierCoeff1D`,
   `boxFourierCoeff_prodSchwartz`):**
   `boxFourierCoeff n F K M` is `ℂ`-linear in `F` and factors exactly on tensor products:
   `boxFourierCoeff n (prodSchwartz f) K M = ∏ j, boxFourierCoeff1D (f j) (K j) (M j)`.
2. **Rapid Decay (`boxFourierCoeff_rapid_decay`, `boxFourierCoeff_rapid_decay_norm`):**
   For every `P, Q : ℕ`, `boxFourierCoeff n F K M` decays faster than
   `∏ j, ∏ μ, (1 + |K j μ|)^{-P} (1 + |M j μ|)^{-Q}` bounded by finitely many Schwartz seminorms
   of `F`.
3. **Absolute Convergence in the Schwartz Topology (`hasSum_schwartz_tensor_expansion`,
   `hasSum_testFn4D_box_expansion`):**
   Every `F : SchwartzConfig n` equals
   `∑'_{K, M} boxFourierCoeff n F K M • prodSchwartz (fun j => fourierBoxTestFn (K j) (M j))`
   with absolute convergence in every Schwartz seminorm.
4. **Density of Algebraic Tensor Products (`dense_span_prodSchwartz`):**
   `Submodule.span ℂ (Set.range (prodSchwartz (m := n)))` is dense in `SchwartzConfig n`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex

noncomputable section

/-! ### Section 1: Flattening Equivalences and Periodic-Box Fourier Coefficients -/

/-- Coordinate-flattening continuous `ℝ`-linear equivalence `(Fin n → Momentum) ≃L[ℝ] (Fin (n * 4) → ℝ)`. -/
def flatConfigEquiv (n : ℕ) : (Fin n → Momentum) ≃L[ℝ] (Fin (n * 4) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      invFun := fun z j μ => z (finProdFinEquiv (j, μ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext j μ; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun z => by funext i; dsimp only; rw [Equiv.apply_symm_apply] }

lemma opNorm_flatConfigEquiv_symm_le (n : ℕ) :
    ‖(flatConfigEquiv n).symm.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun μ =>
        norm_le_pi_norm z (finProdFinEquiv (j, μ))

/-- Coordinate-flattening equivalence `(Fin n → Lat4) ≃ (Fin (n * 4) → ℤ)`. -/
def flatLatEquiv (n : ℕ) : (Fin n → Lat4) ≃ (Fin (n * 4) → ℤ) where
  toFun K i := K (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v j μ := v (finProdFinEquiv (j, μ))
  left_inv K := by funext j μ; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv v := by funext i; dsimp only; rw [Equiv.apply_symm_apply]

/-- Cast an `n`-point 4D lattice index `K : Fin n → Lat4` to `Fin n → Momentum`. -/
def configLatToMom (n : ℕ) (K : Fin n → Lat4) : Fin n → Momentum :=
  fun j => lat4ToMom (K j)

/-- Box-localized shifted function `y ↦ (∏ j, ψ₀(y j)) * F (y + K)` on `(ℝ⁴)^n`. -/
def boxLocalizeShift (n : ℕ) (F : SchwartzConfig n) (K : Fin n → Lat4) (y : Fin n → Momentum) : ℂ :=
  (∏ j : Fin n, psi0_4D (y j)) * F (y + configLatToMom n K)

/-- `(4n)`-dimensional periodic-box Fourier coefficient of `F : SchwartzConfig n` in box `K` at frequency `M`. -/
def boxFourierCoeff (n : ℕ) (F : SchwartzConfig n) (K M : Fin n → Lat4) : ℂ :=
  multiFourierCoeff (n * 4) (boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm) (flatLatEquiv n M)

/-- Single-variable 4D periodic-box Fourier coefficient of `f : TestFn4D`. -/
def boxFourierCoeff1D (f : TestFn4D) (k m : Lat4) : ℂ :=
  multiFourierCoeff 4 (fun y : Momentum => psi0_4D y * f (y + lat4ToMom k)) m

private lemma contDiff_psi0_prod (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin n → Momentum => ∏ j : Fin n, psi0_4D (y j)) := by
  have h1 : ∀ s : Finset (Fin n), ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin n → Momentum => ∏ j ∈ s, psi0_4D (y j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const (c := (1 : ℂ))
    | insert a s ha ih =>
      rw [show (fun y : Fin n → Momentum => ∏ j ∈ insert a s, psi0_4D (y j)) =
          fun y => psi0_4D (y a) * ∏ j ∈ s, psi0_4D (y j) from funext fun y => Finset.prod_insert ha]
      exact (contDiff_psi0_4D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Momentum) a).contDiff).mul ih
  exact h1 Finset.univ

private lemma contDiff_boxLocalizeShift (n : ℕ) (F : SchwartzConfig n) (K : Fin n → Lat4) :
    ContDiff ℝ (⊤ : ℕ∞) (boxLocalizeShift n F K) :=
  (contDiff_psi0_prod n).mul ((F.smooth ⊤).comp (contDiff_id.add (contDiff_const (c := configLatToMom n K))))

private lemma boxLocalizeShift_flat_support (n : ℕ) (F : SchwartzConfig n) (K : Fin n → Lat4) :
    ∀ z : Fin (n * 4) → ℝ, (∃ i, 2 ≤ |z i|) →
      (boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm) z = 0 := by
  rintro z ⟨i, hi⟩
  let j : Fin n := (finProdFinEquiv.symm i).1
  let μ : Fin 4 := (finProdFinEquiv.symm i).2
  have hcoord : ((flatConfigEquiv n).symm z) j μ = z i := by
    change z (finProdFinEquiv (finProdFinEquiv.symm i)) = z i
    rw [Equiv.apply_symm_apply]
  have hnorm : 3 / 4 ≤ ‖((flatConfigEquiv n).symm z) j‖ := by
    have h1 : |z i| ≤ ‖((flatConfigEquiv n).symm z) j‖ := by
      rw [← hcoord]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (((flatConfigEquiv n).symm z) j) μ
    linarith
  change (∏ k : Fin n, psi0_4D (((flatConfigEquiv n).symm z) k)) * _ = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (psi0_4D_eq_zero_of_norm_ge hnorm), zero_mul]

lemma boxFourierCoeff_add (n : ℕ) (F G : SchwartzConfig n) (K M : Fin n → Lat4) :
    boxFourierCoeff n (F + G) K M = boxFourierCoeff n F K M + boxFourierCoeff n G K M := by
  unfold boxFourierCoeff
  have hfn : (boxLocalizeShift n (F + G) K ∘ (flatConfigEquiv n).symm) =
      fun z => (boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm) z +
        (boxLocalizeShift n G K ∘ (flatConfigEquiv n).symm) z := funext fun z => by
    simp [boxLocalizeShift, mul_add]
  rw [hfn]
  exact multiFourierCoeff_add
    ((contDiff_boxLocalizeShift n F K).continuous.comp (flatConfigEquiv n).symm.continuous)
    ((contDiff_boxLocalizeShift n G K).continuous.comp (flatConfigEquiv n).symm.continuous)
    (flatLatEquiv n M)

lemma boxFourierCoeff_smul (n : ℕ) (c : ℂ) (F : SchwartzConfig n) (K M : Fin n → Lat4) :
    boxFourierCoeff n (c • F) K M = c * boxFourierCoeff n F K M := by
  unfold boxFourierCoeff
  have hfn : (boxLocalizeShift n (c • F) K ∘ (flatConfigEquiv n).symm) =
      fun z => c * (boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm) z := funext fun z => by
    simp [boxLocalizeShift]; ring
  rw [hfn, multiFourierCoeff_smul]

/-- Exact tensor-product factorization of periodic-box Fourier coefficients on `prodSchwartz f`. -/
theorem boxFourierCoeff_prodSchwartz (n : ℕ) (f : Fin n → TestFn4D) (K M : Fin n → Lat4) :
    boxFourierCoeff n (prodSchwartz f) K M = ∏ j : Fin n, boxFourierCoeff1D (f j) (K j) (M j) := by
  unfold boxFourierCoeff boxFourierCoeff1D
  have hfn : (boxLocalizeShift n (prodSchwartz f) K ∘ (flatConfigEquiv n).symm) =
      fun z => ∏ j : Fin n,
        (fun y : Fin 4 → ℝ => psi0_4D y * f j (y + lat4ToMom (K j)))
          (fun μ => z (finProdFinEquiv (j, μ))) := funext fun z => by
    change (∏ j : Fin n, psi0_4D (((flatConfigEquiv n).symm z) j)) *
        (∏ j : Fin n, f j (((flatConfigEquiv n).symm z) j + lat4ToMom (K j))) = _
    rw [← Finset.prod_mul_distrib]; rfl
  rw [hfn]
  exact multiFourierCoeff_block_prod n (fun j y => psi0_4D y * f j (y + lat4ToMom (K j))) M

/-! ### Section 2: Rapid Decay of `boxFourierCoeff n F K M` -/

/-- **Rapid Decay of Periodic-Box Fourier Coefficients:**
For every `n, P, Q : ℕ`, there exists `C ≥ 0` such that for all `F : SchwartzConfig n` and
all lattice/frequency indices `K, M : Fin n → Lat4`,
`(∏ j, ∏ μ, (1 + |K j μ|)^P * (1 + |M j μ|)^Q) * ‖boxFourierCoeff n F K M‖` is bounded by
`C` times finitely many Schwartz seminorms of `F`. -/
theorem boxFourierCoeff_rapid_decay (n P Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : SchwartzConfig n) (K M : Fin n → Lat4),
      (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ P * (1 + |(M j μ : ℝ)|) ^ Q) *
        ‖boxFourierCoeff n F K M‖ ≤
        C * ∑ b ∈ Finset.range (n * 4 * Q + 1),
          (SchwartzMap.seminorm ℂ 0 b F + SchwartzMap.seminorm ℂ (n * 4 * P) b F) := by
  have hpsi_bd (a : ℕ) : ∃ Ba : ℝ, 0 ≤ Ba ∧ ∀ y : Fin n → Momentum,
      ‖iteratedFDeriv ℝ a (fun y' : Fin n → Momentum => ∏ j : Fin n, psi0_4D (y' j)) y‖ ≤ Ba := by
    let Kset : Set (Fin n → Momentum) := Metric.closedBall 0 1
    have hcont : Continuous fun y : Fin n → Momentum =>
        ‖iteratedFDeriv ℝ a (fun y' : Fin n → Momentum => ∏ j : Fin n, psi0_4D (y' j)) y‖ :=
      ((contDiff_psi0_prod n).continuous_iteratedFDeriv (m := a) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : Fin n → Momentum) 1).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := hB0 y (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · push Not at hy
      have hopen : IsOpen { y' : Fin n → Momentum | (3 / 4 : ℝ) < ‖y'‖ } :=
        isOpen_lt continuous_const continuous_norm
      have hev : (fun y' : Fin n → Momentum => ∏ j : Fin n, psi0_4D (y' j)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds (show (3 / 4 : ℝ) < ‖y‖ by linarith)) fun y' hy' => by
          have hy'_gt : (3 / 4 : ℝ) < ‖y'‖ := hy'
          have hex : ∃ j : Fin n, 3 / 4 ≤ ‖y' j‖ := by
            by_contra hall; push Not at hall
            have hlt : ‖y'‖ < 3 / 4 := (pi_norm_lt_iff (by norm_num)).mpr hall
            linarith
          rcases hex with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (psi0_4D_eq_zero_of_norm_ge hj)
      rw [(hev.iteratedFDeriv ℝ a).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose Ba hBa_nn hBa using hpsi_bd
  let D : ℕ := n * 4
  let Ck (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ba i
  have hCk_nn (k : ℕ) : 0 ≤ Ck k := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hBa_nn i)
  let C0 : ℝ := ∑ k ∈ Finset.range (D * Q + 1), Ck k
  have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg fun k _ => hCk_nn k
  let C : ℝ := (4 : ℝ) ^ (D * Q) * (4 : ℝ) ^ (D * P) * C0
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun F K M => ?_⟩
  let g : (Fin D → ℝ) → ℂ := boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_boxLocalizeShift n F K).comp (flatConfigEquiv n).symm.contDiff
  have hg_supp : ∀ z : Fin D → ℝ, (∃ i, 2 ≤ |z i|) → g z = 0 := boxLocalizeShift_flat_support n F K
  let WK : ℝ := ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ P
  have hWK_pos : 0 < WK := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  let SF : ℝ := ∑ b ∈ Finset.range (D * Q + 1),
    (SchwartzMap.seminorm ℂ 0 b F + SchwartzMap.seminorm ℂ (D * P) b F)
  have hSF_nn : 0 ≤ SF := Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let B : ℝ := WK⁻¹ * ((4 : ℝ) ^ (D * P) * C0 * SF)
  have hB_nn : 0 ≤ B := by positivity
  have hB_bound : ∀ k ≤ D * Q, ∀ z : Fin D → ℝ, (∀ i, |z i| ≤ 2) → ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
    intro k hk z _
    let y : Fin n → Momentum := (flatConfigEquiv n).symm z
    have hcomp : ‖iteratedFDeriv ℝ k g z‖ ≤ ‖iteratedFDeriv ℝ k (boxLocalizeShift n F K) y‖ := by
      let L : (Fin D → ℝ) →L[ℝ] (Fin n → Momentum) := (flatConfigEquiv n).symm.toContinuousLinearMap
      change ‖iteratedFDeriv ℝ k (boxLocalizeShift n F K ∘ ⇑L) z‖ ≤ ‖iteratedFDeriv ℝ k (boxLocalizeShift n F K) (L z)‖
      rw [L.iteratedFDeriv_comp_right
        ((contDiff_boxLocalizeShift n F K).of_le (WithTop.coe_le_coe.mpr le_top)) z le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => opNorm_flatConfigEquiv_symm_le n)
          (norm_nonneg _)).trans_eq (mul_one _))
    refine hcomp.trans ?_
    by_cases hy : ‖y‖ ≤ 1
    · rw [show B = ((4 : ℝ) ^ (D * P) * C0 * SF) / WK by dsimp only [B]; ring, le_div_iff₀' hWK_pos]
      have hWK_le : WK ≤ (4 : ℝ) ^ (D * P) * (1 + ‖y + configLatToMom n K‖ ^ (D * P)) := by
        have hfac (j : Fin n) (μ : Fin 4) :
            (1 + |(K j μ : ℝ)|) ^ P ≤ (2 * (1 + ‖y + configLatToMom n K‖)) ^ P := by
          refine pow_le_pow_left₀ (by positivity) ?_ P
          have hky : |(K j μ : ℝ)| ≤ |y j μ + (K j μ : ℝ)| + |y j μ| := by
            simpa [add_sub_cancel_left] using abs_sub (y j μ + (K j μ : ℝ)) (y j μ)
          have h1 : |y j μ + (K j μ : ℝ)| ≤ ‖y + configLatToMom n K‖ := by
            have := (norm_le_pi_norm (y + configLatToMom n K) j)
            have hμ := norm_le_pi_norm ((y + configLatToMom n K) j) μ
            simpa [configLatToMom, lat4ToMom, Real.norm_eq_abs] using hμ.trans this
          have h2 : |y j μ| ≤ 1 := by
            have := (norm_le_pi_norm (y j) μ).trans ((norm_le_pi_norm y j).trans hy)
            simpa [Real.norm_eq_abs] using this
          linarith [norm_nonneg (y + configLatToMom n K)]
        calc WK = ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ P := rfl
          _ ≤ ∏ _j : Fin n, ∏ _μ : Fin 4, (2 * (1 + ‖y + configLatToMom n K‖)) ^ P :=
              Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun j _ =>
                Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ => hfac j μ
          _ = (2 * (1 + ‖y + configLatToMom n K‖)) ^ (D * P) := by
              simp [D, Finset.prod_const, ← pow_mul]; ring
          _ = (2 : ℝ) ^ (D * P) * (1 + ‖y + configLatToMom n K‖) ^ (D * P) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (D * P) * ((2 : ℝ) ^ (D * P) * (1 + ‖y + configLatToMom n K‖ ^ (D * P))) :=
              mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow _ (norm_nonneg _) _) (by positivity)
          _ = (4 : ℝ) ^ (D * P) * (1 + ‖y + configLatToMom n K‖ ^ (D * P)) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞))
        (f := fun y' : Fin n → Momentum => ∏ j : Fin n, psi0_4D (y' j))
        (g := fun y' : Fin n → Momentum => F (y' + configLatToMom n K))
        (contDiff_psi0_prod n)
        ((F.smooth ⊤).comp (contDiff_id.add (contDiff_const (c := configLatToMom n K))))
        y (WithTop.coe_le_coe.mpr le_top)
      have hshift (b : ℕ) :
          (1 + ‖y + configLatToMom n K‖ ^ (D * P)) *
            ‖iteratedFDeriv ℝ b (fun y' => F (y' + configLatToMom n K)) y‖ ≤
          SchwartzMap.seminorm ℂ 0 b F + SchwartzMap.seminorm ℂ (D * P) b F := by
        rw [iteratedFDeriv_comp_add_right b (configLatToMom n K) y, add_mul, one_mul]
        exact add_le_add (by simpa using SchwartzMap.le_seminorm ℂ 0 b F (y + configLatToMom n K))
          (SchwartzMap.le_seminorm ℂ (D * P) b F (y + configLatToMom n K))
      have hCk_le : Ck k ≤ C0 :=
        Finset.single_le_sum (fun r _ => hCk_nn r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      calc WK * ‖iteratedFDeriv ℝ k (boxLocalizeShift n F K) y‖
          ≤ ((4 : ℝ) ^ (D * P) * (1 + ‖y + configLatToMom n K‖ ^ (D * P))) *
              ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y' => ∏ j : Fin n, psi0_4D (y' j)) y‖ *
                ‖iteratedFDeriv ℝ (k - i) (fun y' => F (y' + configLatToMom n K)) y‖ :=
            mul_le_mul hWK_le hleib (norm_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ (D * P) * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y' => ∏ j : Fin n, psi0_4D (y' j)) y‖ *
              ((1 + ‖y + configLatToMom n K‖ ^ (D * P)) *
                ‖iteratedFDeriv ℝ (k - i) (fun y' => F (y' + configLatToMom n K)) y‖) := by
            rw [mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (4 : ℝ) ^ (D * P) * ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * Ba i) * SF := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            have hbi : k - i ∈ Finset.range (D * Q + 1) := Finset.mem_range.mpr (by omega)
            have hterm : (1 + ‖y + configLatToMom n K‖ ^ (D * P)) *
                ‖iteratedFDeriv ℝ (k - i) (fun y' => F (y' + configLatToMom n K)) y‖ ≤ SF :=
              (hshift (k - i)).trans (Finset.single_le_sum
                (fun r _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hbi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hBa i y) (Nat.cast_nonneg _)) hterm
              (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hBa_nn i))
        _ = (4 : ℝ) ^ (D * P) * (Ck k * SF) := by rw [← Finset.sum_mul]
        _ ≤ (4 : ℝ) ^ (D * P) * (C0 * SF) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCk_le hSF_nn) (by positivity)
        _ = (4 : ℝ) ^ (D * P) * C0 * SF := by ring
    · push Not at hy
      have hopen : IsOpen { y' : Fin n → Momentum | (3 / 4 : ℝ) < ‖y'‖ } :=
        isOpen_lt continuous_const continuous_norm
      have hev : boxLocalizeShift n F K =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds (show (3 / 4 : ℝ) < ‖y‖ by linarith)) fun y' hy' => by
          have hy'_gt : (3 / 4 : ℝ) < ‖y'‖ := hy'
          have hex : ∃ j : Fin n, 3 / 4 ≤ ‖y' j‖ := by
            by_contra hall; push Not at hall
            exact absurd ((pi_norm_lt_iff (by norm_num)).mpr hall) (not_lt.mpr (le_of_lt hy'_gt))
          rcases hex with ⟨j, hj⟩
          change (∏ m : Fin n, psi0_4D (y' m)) * _ = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (psi0_4D_eq_zero_of_norm_ge hj), zero_mul]
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact hB_nn
  have hdec := norm_multiFourierCoeff_decay Q hg_cd hg_supp hB_nn hB_bound (flatLatEquiv n M)
  have hMprod : ∏ i : Fin D, (1 + |(flatLatEquiv n M i : ℝ)|) ^ Q =
      ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ Q := by
    calc ∏ i : Fin (n * 4), (1 + |(flatLatEquiv n M i : ℝ)|) ^ Q
        = ∏ p : Fin n × Fin 4, (1 + |(M p.1 p.2 : ℝ)|) ^ Q := by
          refine (Equiv.prod_comp finProdFinEquiv _).symm.trans (Finset.prod_congr rfl fun p _ => ?_)
          change (1 + |(M (finProdFinEquiv.symm (finProdFinEquiv p)).1 (finProdFinEquiv.symm (finProdFinEquiv p)).2 : ℝ)|) ^ Q = _
          rw [Equiv.symm_apply_apply]
      _ = ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ Q := Fintype.prod_prod_type _
  rw [hMprod] at hdec
  have hsplit : (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ P * (1 + |(M j μ : ℝ)|) ^ Q) =
      WK * ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ Q := by
    simp_rw [Finset.prod_mul_distrib]; rfl
  rw [hsplit, mul_assoc]
  calc WK * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ Q) * ‖boxFourierCoeff n F K M‖)
      ≤ WK * ((4 : ℝ) ^ (D * Q) * B) := mul_le_mul_of_nonneg_left hdec hWK_pos.le
    _ = C * SF := by dsimp only [B, C]; field_simp [hWK_pos.ne']

/-! ### Section 3: Absolute Convergence in `SchwartzConfig n` and Density of Algebraic Tensor Products -/

lemma summable_seminorm_boxFourierCoeff (n a b : ℕ) (F : SchwartzConfig n) :
    Summable (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
      SchwartzMap.seminorm ℂ a b
        (boxFourierCoeff n F KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))) := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := seminorm_prodSchwartz_fourierBoxTestFn_le n a b
  obtain ⟨Cd, hCd_nn, hCd⟩ := boxFourierCoeff_rapid_decay n (a + 2) (b + 2)
  set SF : ℝ := ∑ r ∈ Finset.range (n * 4 * (b + 2) + 1),
    (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ (n * 4 * (a + 2)) r F)
  have hSF_nn : 0 ≤ SF := Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) (fun KM => ?_)
    ((summable_configLat_inv_sq n).mul_left (Cp * (Cd * SF)))
  rw [map_smul_eq_mul]
  have h1 := hCp KM.1 KM.2
  have hnorm_K : ∏ j : Fin n, (1 + ‖KM.1 j‖) ^ a ≤
      ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) (one_add_norm_lat4_le_prod (KM.1 j)) a
  have hnorm_M : ∏ j : Fin n, (1 + ‖KM.2 j‖) ^ b ≤
      ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) (one_add_norm_lat4_le_prod (KM.2 j)) b
  have h2 : SchwartzMap.seminorm ℂ a b (prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) ≤
      Cp * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
            (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCp_nn)
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul hnorm_K hnorm_M (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hdec := hCd F KM.1 KM.2
  have hposK : 0 < ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ 2 :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hposM : 0 < ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ 2 :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hrew : (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ (a + 2) * (1 + |(KM.2 j μ : ℝ)|) ^ (b + 2)) =
      ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
       (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b)) *
      ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ 2) *
       (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ 2)) := by
    simp_rw [pow_add, Finset.prod_mul_distrib]; ring
  rw [hrew] at hdec
  have hprod_bound : ‖boxFourierCoeff n F KM.1 KM.2‖ *
      ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
       (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b)) ≤
      (Cd * SF) * ((∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
                   (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹)) := by
    simp_rw [Finset.prod_inv_distrib]
    rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hposK hposM)]
    linarith [hdec]
  calc ‖boxFourierCoeff n F KM.1 KM.2‖ *
        SchwartzMap.seminorm ℂ a b (prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))
      ≤ ‖boxFourierCoeff n F KM.1 KM.2‖ *
          (Cp * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
                 (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b))) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = Cp * (‖boxFourierCoeff n F KM.1 KM.2‖ *
          ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
           (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b))) := by ring
    _ ≤ Cp * ((Cd * SF) * ((∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
                           (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹))) :=
        mul_le_mul_of_nonneg_left hprod_bound hCp_nn
    _ = (Cp * (Cd * SF)) * ((∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
                            (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹)) := by ring

/-- **Absolute Schwartz-Topology Tensor-Product Expansion on `SchwartzConfig n`:**
Every `F : SchwartzConfig n` is the unconditionally convergent sum in the Fréchet topology of
`SchwartzConfig n` of `boxFourierCoeff n F K M • prodSchwartz (fun j => fourierBoxTestFn (K j) (M j))`. -/
theorem hasSum_schwartz_tensor_expansion (n : ℕ) (F : SchwartzConfig n) :
    HasSum (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
      boxFourierCoeff n F KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) F := by
  refine hasSum_schwartz_of_seminorm_summable (fun a b => summable_seminorm_boxFourierCoeff n a b F) fun x => ?_
  have hsumm_pt : Summable (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
      (boxFourierCoeff n F KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) x) :=
    Summable.of_norm_bounded (summable_seminorm_boxFourierCoeff n 0 0 F) fun KM => by
      simpa [norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℂ 0 0
          (boxFourierCoeff n F KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) x
  have htsum_eq : ∑' KM : (Fin n → Lat4) × (Fin n → Lat4),
      (boxFourierCoeff n F KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) x = F x := by
    rw [Summable.tsum_prod' hsumm_pt fun K => hsumm_pt.comp_injective (Prod.mk_right_injective K)]
    have hinner (K : Fin n → Lat4) :
        ∑' M : Fin n → Lat4,
          (boxFourierCoeff n F K M • prodSchwartz fun j => fourierBoxTestFn (K j) (M j)) x =
        (∏ j : Fin n, psiLat (K j) (x j)) * F x := by
      have hterm (M : Fin n → Lat4) :
          (boxFourierCoeff n F K M • prodSchwartz fun j => fourierBoxTestFn (K j) (M j)) x =
            (∏ j : Fin n, etaLat (K j) (x j)) *
              (boxFourierCoeff n F K M *
                ∏ i : Fin (n * 4), Complex.exp (I * (flatLatEquiv n M i : ℂ) *
                  (flatConfigEquiv n (x - configLatToMom n K) i : ℂ))) := by
        change boxFourierCoeff n F K M * (∏ j : Fin n, fourierBoxTestFn (K j) (M j) (x j)) = _
        simp_rw [fourierBoxTestFn_apply, Finset.prod_mul_distrib]
        have hexp_eq : (∏ j : Fin n, Complex.exp (I * ((∑ μ : Fin 4, (M j μ : ℝ) * (x j μ - (K j μ : ℝ)) : ℝ) : ℂ))) =
            ∏ i : Fin (n * 4), Complex.exp (I * (flatLatEquiv n M i : ℂ) *
              (flatConfigEquiv n (x - configLatToMom n K) i : ℂ)) := by
          rw [← Complex.exp_sum, ← Complex.exp_sum]
          congr 1
          calc ∑ j : Fin n, I * ((∑ μ : Fin 4, (M j μ : ℝ) * (x j μ - (K j μ : ℝ)) : ℝ) : ℂ)
              = ∑ j : Fin n, ∑ μ : Fin 4, I * (M j μ : ℂ) * ((x j μ - (K j μ : ℝ) : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Complex.ofReal_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun μ _ => by push_cast; ring
            _ = ∑ p : Fin n × Fin 4, I * (M p.1 p.2 : ℂ) * ((x p.1 p.2 - (K p.1 p.2 : ℝ) : ℝ) : ℂ) :=
                (Fintype.sum_prod_type (fun p : Fin n × Fin 4 =>
                  I * (M p.1 p.2 : ℂ) * ((x p.1 p.2 - (K p.1 p.2 : ℝ) : ℝ) : ℂ))).symm
            _ = ∑ i : Fin (n * 4), I * (flatLatEquiv n M i : ℂ) *
                  (flatConfigEquiv n (x - configLatToMom n K) i : ℂ) :=
                (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin 4 =>
                  I * (M p.1 p.2 : ℂ) * ((x p.1 p.2 - (K p.1 p.2 : ℝ) : ℝ) : ℂ))).symm
        rw [hexp_eq]; ring
      simp_rw [hterm, tsum_mul_left]
      by_cases hbox : ∀ i : Fin (n * 4), |flatConfigEquiv n (x - configLatToMom n K) i| ≤ Real.pi
      · let g : (Fin (n * 4) → ℝ) → ℂ := boxLocalizeShift n F K ∘ (flatConfigEquiv n).symm
        have hfour := hasSum_multiFourier_pointwise
          ((contDiff_boxLocalizeShift n F K).comp (flatConfigEquiv n).symm.contDiff)
          (boxLocalizeShift_flat_support n F K)
          (flatConfigEquiv n (x - configLatToMom n K)) hbox
        have htsum_M : ∑' M : Fin n → Lat4, boxFourierCoeff n F K M *
            ∏ i : Fin (n * 4), Complex.exp (I * (flatLatEquiv n M i : ℂ) *
              (flatConfigEquiv n (x - configLatToMom n K) i : ℂ)) =
            g (flatConfigEquiv n (x - configLatToMom n K)) := by
          dsimp only [g]
          rw [← hfour.tsum_eq]
          exact (flatLatEquiv n).tsum_eq (fun v => multiFourierCoeff (n * 4) g v *
            ∏ i : Fin (n * 4), Complex.exp (I * (v i : ℂ) *
              (flatConfigEquiv n (x - configLatToMom n K) i : ℂ)))
        rw [htsum_M]
        have hg_val : g (flatConfigEquiv n (x - configLatToMom n K)) =
            (∏ j : Fin n, psiLat (K j) (x j)) * F x := by
          dsimp only [g]
          rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
          simp only [boxLocalizeShift, sub_add_cancel, psiLat]; rfl
        rw [hg_val, ← mul_assoc, ← Finset.prod_mul_distrib]
        simp_rw [etaLat_mul_psiLat]
      · push Not at hbox
        rcases hbox with ⟨i, hi⟩
        let j : Fin n := (finProdFinEquiv.symm i).1
        let μ : Fin 4 := (finProdFinEquiv.symm i).2
        have hpi2 : (2 : ℝ) ≤ ‖x j - lat4ToMom (K j)‖ := by
          have h1 : |x j μ - (K j μ : ℝ)| ≤ ‖x j - lat4ToMom (K j)‖ := by
            simpa [lat4ToMom, Real.norm_eq_abs] using norm_le_pi_norm (x j - lat4ToMom (K j)) μ
          have h2 : flatConfigEquiv n (x - configLatToMom n K) i = x j μ - (K j μ : ℝ) := rfl
          rw [h2] at hi
          linarith [Real.pi_gt_three]
        have heta0 : etaLat (K j) (x j) = 0 := eta0_4D_eq_zero_of_norm_ge hpi2
        have hpsi0 : psiLat (K j) (x j) = 0 := psi0_4D_eq_zero_of_norm_ge (by linarith)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) heta0, Finset.prod_eq_zero (Finset.mem_univ j) hpsi0,
          zero_mul, zero_mul]
    simp_rw [hinner, tsum_mul_right]
    choose sk hsk_zero hsk_sum using fun j : Fin n => psiLat_finite_sum (x j)
    let S : Finset (Fin n → Lat4) := Fintype.piFinset sk
    have hzero_out : ∀ K ∉ S, ∏ j : Fin n, psiLat (K j) (x j) = 0 := fun K hK => by
      have hex : ∃ j : Fin n, K j ∉ sk j := by
        by_contra hall; push Not at hall
        exact hK (Fintype.mem_piFinset.mpr hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hsk_zero j (K j) hj)
    rw [tsum_eq_sum hzero_out,
      (Finset.prod_univ_sum (t := sk) (f := fun j k => psiLat k (x j))).symm,
      Finset.prod_eq_one fun j _ => hsk_sum j, one_mul]
  rw [← htsum_eq]
  exact hsumm_pt.hasSum

/-- 1-variable periodic-box Fourier expansion in the Fréchet topology of `TestFn4D`. -/
theorem hasSum_testFn4D_box_expansion (f : TestFn4D) :
    HasSum (fun km : Lat4 × Lat4 => boxFourierCoeff1D f km.1 km.2 • fourierBoxTestFn km.1 km.2) f := by
  let e1 : Momentum ≃L[ℝ] (Fin 1 → Momentum) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x _ => x, invFun := fun y => y 0
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by rw [Fin.eq_zero i] }
  let F1 : SchwartzConfig 1 := prodSchwartz (fun _ : Fin 1 => f)
  have h1 := hasSum_schwartz_tensor_expansion 1 F1
  have hpull : HasSum (fun KM : (Fin 1 → Lat4) × (Fin 1 → Lat4) =>
      schwartzCompCLE e1 (boxFourierCoeff 1 F1 KM.1 KM.2 • prodSchwartz fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)))
      (schwartzCompCLE e1 F1) :=
    (schwartzCompCLE e1).toContinuousLinearMap.hasSum h1
  have hF1_eq : schwartzCompCLE e1 F1 = f := by
    ext x; change ∏ _j : Fin 1, f x = f x; simp
  rw [hF1_eq] at hpull
  let eLat : (Lat4 × Lat4) ≃ ((Fin 1 → Lat4) × (Fin 1 → Lat4)) :=
    { toFun := fun p => (fun _ => p.1, fun _ => p.2)
      invFun := fun P => (P.1 0, P.2 0)
      left_inv := fun _ => rfl
      right_inv := fun P => Prod.ext (funext fun i => by rw [Fin.eq_zero i]) (funext fun i => by rw [Fin.eq_zero i]) }
  refine ((Equiv.hasSum_iff eLat).mpr hpull).congr_fun fun km => ?_
  change boxFourierCoeff1D f km.1 km.2 • fourierBoxTestFn km.1 km.2 =
    schwartzCompCLE e1 (boxFourierCoeff 1 F1 (fun _ => km.1) (fun _ => km.2) •
      prodSchwartz fun j => fourierBoxTestFn km.1 km.2)
  rw [map_smul]
  have hcoeff : boxFourierCoeff 1 F1 (fun _ => km.1) (fun _ => km.2) = boxFourierCoeff1D f km.1 km.2 := by
    have h := boxFourierCoeff_prodSchwartz 1 (fun _ => f) (fun _ => km.1) (fun _ => km.2)
    simpa [F1] using h
  have hfn : schwartzCompCLE e1 (prodSchwartz fun _ : Fin 1 => fourierBoxTestFn km.1 km.2) =
      fourierBoxTestFn km.1 km.2 := by
    ext x; change ∏ _j : Fin 1, fourierBoxTestFn km.1 km.2 x = _; simp
  rw [hcoeff, hfn]

/-- **Density of Algebraic Tensor Products in `SchwartzConfig n`:**
The linear span of elementary tensor products `prodSchwartz f` (`f : Fin n → TestFn4D`) is dense
in `SchwartzConfig n = 𝓢((ℝ⁴)^n, ℂ)`. -/
theorem dense_span_prodSchwartz (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range (prodSchwartz (m := n))) : Set (SchwartzConfig n)) := by
  intro F
  refine mem_closure_of_tendsto (hasSum_schwartz_tensor_expansion n F)
    (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun KM _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun j => fourierBoxTestFn (KM.1 j) (KM.2 j), rfl⟩

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
