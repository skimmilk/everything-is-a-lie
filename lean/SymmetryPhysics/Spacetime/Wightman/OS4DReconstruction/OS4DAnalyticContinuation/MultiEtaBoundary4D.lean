/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidTwoPtMatch4D

/-!
# Multi-Parameter Imaginary-Shift Boundary Convergence for `tubeLaplace`

Extends the one-parameter boundary-value theorem `tendsto_tubeLaplace_schwartz` to arbitrary
multi-parameter imaginary shifts `η : Fin m → Momentum` in `(ClosedForwardCone)^m`:

1. `coneExpSchwartz`: constructs the Schwartz function
   `p ↦ coneCutoff m p * exp (phaseCLM (I • ofRealConfig η) p) * ψ p` for any
   `η : Fin m → Momentum` with `∀ k, η k ∈ ClosedForwardCone`.
2. `seminorm_coneExpSchwartz_sub_le`: Lipschitz bound in `‖η₁ - η₂‖` via
   `norm_iteratedFDeriv_cexp_sub_le` on `tsupport (coneCutoff m)`.
3. `tubeLaplaceEtaVal`: defines `T ((nPointMinkFourierPosCLE m).symm (coneExpSchwartz η hη (ℱ φ)))`
   and proves:
   - `tubeLaplaceEtaVal_zero`: `tubeLaplaceEtaVal hsupp 0 _ φ = T φ`;
   - `tubeLaplaceEtaVal_eq_integral`: agrees with `∫ x, φ x * tubeLaplace m T (ofRealConfig x + I • ofRealConfig η)`
     whenever `∀ k, η k ∈ ForwardCone`;
   - `tendsto_tubeLaplaceEtaVal`: continuous in `η ∈ (ClosedForwardCone)^m` along any filter;
   - `tendsto_tubeLaplace_schwartz_eta`: for `η → η₀` in `(ForwardCone)^m`,
     `∫ x, φ x * tubeLaplace m T (ofRealConfig x + I • ofRealConfig η) → tubeLaplaceEtaVal hsupp η₀ hη₀ φ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

private lemma minkowskiBilin_nonneg_of_closedForwardCone {q v : Momentum}
    (hq : q ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (hv : v ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    0 ≤ minkowskiBilin q v := by
  have hq0 : 0 ≤ q 0 := hq.1
  have hv0 : 0 ≤ v 0 := hv.1
  have hq2 : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
    have := hq.2; unfold minkowskiQuad at this; linarith
  have hv2 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by
    have := hv.2; unfold minkowskiQuad at this; linarith
  have hcs : (q 1 * v 1 + q 2 * v 2 + q 3 * v 3) ^ 2 ≤
      (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (q 1 * v 2 - q 2 * v 1), sq_nonneg (q 1 * v 3 - q 3 * v 1),
      sq_nonneg (q 2 * v 3 - q 3 * v 2)]
  have hprod : (q 1 * v 1 + q 2 * v 2 + q 3 * v 3) ^ 2 ≤ (q 0 * v 0) ^ 2 := by
    calc (q 1 * v 1 + q 2 * v 2 + q 3 * v 3) ^ 2
        ≤ (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := hcs
      _ ≤ q 0 ^ 2 * v 0 ^ 2 := mul_le_mul hq2 hv2 (by positivity) (by positivity)
      _ = (q 0 * v 0) ^ 2 := by ring
  have hle : q 1 * v 1 + q 2 * v 2 + q 3 * v 3 ≤ q 0 * v 0 := by
    nlinarith [mul_nonneg hq0 hv0]
  unfold minkowskiBilin minkDot; linarith

private lemma phaseCLM_imag_re_le {m : ℕ} {η : Fin m → Momentum}
    (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone) {p : Fin m → Momentum}
    (hp : p ∈ tsupport (coneCutoff m)) :
    (phaseCLM (I • ofRealConfig η) p).re ≤ 3 * ∑ k : Fin m, η k 0 := by
  let L : (Fin m → Momentum) →L[ℝ] ℂ := phaseCLM (I • ofRealConfig η)
  let R : ℝ := 3 * ∑ k : Fin m, η k 0
  have hclosed : IsClosed {q : Fin m → Momentum | (L q).re ≤ R} :=
    isClosed_le (Complex.continuous_re.comp L.continuous) continuous_const
  refine closure_minimal (fun q hq => ?_) hclosed hp
  have hall : ∀ k : Fin m, coneCutoff1 1 (q k) ≠ 0 := fun k hk => hq (by
    unfold coneCutoff coneCutoffScale
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
  have hre_eq : (L q).re = -∑ k : Fin m, minkowskiBilin (q k) (η k) := by
    change (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (q k)) (I • ofRealVec (η k))).re = _
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec]
  change (L q).re ≤ R
  rw [hre_eq, neg_le]
  have hsum : ∑ k : Fin m, (-3 * η k 0) ≤ ∑ k : Fin m, minkowskiBilin (q k) (η k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hshift := add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero zero_lt_one (hall k)
    have hnn := minkowskiBilin_nonneg_of_closedForwardCone hshift (hη k)
    have hexp : minkowskiBilin (q k + ![3 * 1, 0, 0, 0]) (η k) = minkowskiBilin (q k) (η k) + 3 * η k 0 := by
      simp [minkowskiBilin, minkDot]; ring
    linarith
  have hneg : ∑ k : Fin m, (-3 * η k 0) = -R := by
    dsimp only [R]; rw [← Finset.mul_sum]; ring
  linarith

private lemma norm_phaseCLM_imag_le {m : ℕ} (η : Fin m → Momentum) :
    ‖phaseCLM (I • ofRealConfig η)‖ ≤ 4 * (m : ℝ) * ‖η‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  change ‖I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η k))‖ ≤ _
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : Fin m) : ‖minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η k))‖ ≤ 4 * ‖η‖ * ‖p‖ := by
    have h1 : minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η k)) =
        I * ((minkowskiBilin (p k) (η k) : ℝ) : ℂ) := by
      simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec]; ring
    rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoord (μ : Fin 4) : |p k μ * η k μ| ≤ ‖η‖ * ‖p‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (η k) μ).trans (norm_le_pi_norm η k))
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (p k) μ).trans (norm_le_pi_norm p k))
        (abs_nonneg _) (norm_nonneg _)
    unfold minkowskiBilin minkDot
    have htri : |p k 0 * η k 0 - p k 1 * η k 1 - p k 2 * η k 2 - p k 3 * η k 3| ≤
        |p k 0 * η k 0| + |p k 1 * η k 1| + |p k 2 * η k 2| + |p k 3 * η k 3| := by
      have h01 := abs_sub (p k 0 * η k 0) (p k 1 * η k 1)
      have h012 := abs_sub (p k 0 * η k 0 - p k 1 * η k 1) (p k 2 * η k 2)
      have h0123 := abs_sub (p k 0 * η k 0 - p k 1 * η k 1 - p k 2 * η k 2) (p k 3 * η k 3)
      linarith
    linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  calc ∑ k : Fin m, ‖minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η k))‖
      ≤ ∑ _k : Fin m, (4 * ‖η‖ * ‖p‖) := Finset.sum_le_sum fun k _ => hterm k
    _ = 4 * (m : ℝ) * ‖η‖ * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Schwartz function `p ↦ coneCutoff m p * exp (phaseCLM (I • ofRealConfig η) p) * ψ p`
for any `η : Fin m → Momentum` with `∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone`. -/
def coneExpSchwartz {m : ℕ} (η : Fin m → Momentum)
    (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (ψ : SchwartzConfig m) : SchwartzConfig m where
  toFun p := (SchwartzMap.smulLeftCLM ℂ (coneCutoff m) ψ) p * Complex.exp (phaseCLM (I • ofRealConfig η) p)
  smooth' := ((SchwartzMap.smulLeftCLM ℂ (coneCutoff m) ψ).smooth ⊤).mul
    (contDiff_cexp_real.comp (phaseCLM (I • ofRealConfig η)).contDiff)
  decay' K N := by
    let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (coneCutoff m) ψ
    let L : (Fin m → Momentum) →L[ℝ] ℂ := phaseCLM (I • ofRealConfig η)
    let R : ℝ := 3 * ∑ k : Fin m, η k 0
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * SchwartzMap.seminorm ℂ K i ψ₀ *
        (‖L‖ ^ (N - i) * Real.exp R), fun p => ?_⟩
    by_cases hp : p ∈ tsupport (coneCutoff m)
    · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (ψ₀.smooth ⊤)
        (contDiff_cexp_real.comp L.contDiff) p (n := N) (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hexp_bd : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (L q)) p‖ ≤
          ‖L‖ ^ (N - i) * Real.exp R := by
        rw [iteratedFDeriv_cexp_comp_CLM_eq, norm_smul, Complex.norm_exp, mul_comm (‖L‖ ^ (N - i))]
        exact mul_le_mul (Real.exp_le_exp.mpr (phaseCLM_imag_re_le hη hp))
          (norm_prodCLM_le (N - i) L) (norm_nonneg _) (Real.exp_pos _).le
      calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (L q)) p‖)
          ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ * (‖L‖ ^ (N - i) * Real.exp R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_bd (by positivity))
              (pow_nonneg (norm_nonneg p) K)
        _ = (N.choose i : ℝ) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖) * (‖L‖ ^ (N - i) * Real.exp R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (SchwartzMap.le_seminorm ℂ K i ψ₀ p) (Nat.cast_nonneg _)) (by positivity)
    · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
      have hev : (fun q => ψ₀ q * Complex.exp (L q)) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
          have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
          have hψ0 : ψ₀ q = 0 := by
            dsimp only [ψ₀]
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul, h0, zero_mul]
          dsimp only; rw [hψ0, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by positivity

lemma coneExpSchwartz_apply {m : ℕ} (η : Fin m → Momentum)
    (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (ψ : SchwartzConfig m) (p : Fin m → Momentum) :
    coneExpSchwartz η hη ψ p =
      coneCutoff m p * ψ p * Complex.exp (phaseCLM (I • ofRealConfig η) p) := by
  change (SchwartzMap.smulLeftCLM ℂ (coneCutoff m) ψ) p * Complex.exp (phaseCLM (I • ofRealConfig η) p) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]

/-- Lipschitz seminorm estimate for `η ↦ coneExpSchwartz η hη ψ` on bounded subsets of
`(ClosedForwardCone)^m`. -/
lemma seminorm_coneExpSchwartz_sub_le {m : ℕ} (ψ : SchwartzConfig m) (B : ℝ) (hB : 0 ≤ B)
    (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η₁ η₂ : Fin m → Momentum}
      (hη₁ : ∀ k, η₁ k ∈ Spacetime.WightmanTube.ClosedForwardCone)
      (hη₂ : ∀ k, η₂ k ∈ Spacetime.WightmanTube.ClosedForwardCone),
      ‖η₁‖ ≤ B → ‖η₂‖ ≤ B →
      SchwartzMap.seminorm ℂ K N (coneExpSchwartz η₁ hη₁ ψ - coneExpSchwartz η₂ hη₂ ψ) ≤
        C * ‖η₁ - η₂‖ := by
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (coneCutoff m) ψ
  let M : ℝ := 4 * (m : ℝ) * B + 1
  let R : ℝ := 3 * (m : ℝ) * B
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (M ^ (N - i) * SchwartzMap.seminorm ℂ (K + 1) i ψ₀ +
        ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * SchwartzMap.seminorm ℂ K i ψ₀) *
      Real.exp R * (4 * (m : ℝ)),
    Finset.sum_nonneg fun _ _ => by positivity, fun {η₁ η₂} hη₁ hη₂ hB₁ hB₂ => ?_⟩
  let L₁ : (Fin m → Momentum) →L[ℝ] ℂ := phaseCLM (I • ofRealConfig η₁)
  let L₂ : (Fin m → Momentum) →L[ℝ] ℂ := phaseCLM (I • ofRealConfig η₂)
  have hL_sub : L₁ - L₂ = phaseCLM (I • ofRealConfig (η₁ - η₂)) := by
    ext p; change (I * ∑ k, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η₁ k))) -
      (I * ∑ k, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η₂ k))) =
      I * ∑ k, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec ((η₁ - η₂) k))
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (I * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp [minkowskiBilinC, ofRealVec]; ring
  have hLdiff : ‖L₁ - L₂‖ ≤ 4 * (m : ℝ) * ‖η₁ - η₂‖ := by
    rw [hL_sub]; exact norm_phaseCLM_imag_le (η₁ - η₂)
  have hM_ge : max ‖L₁‖ ‖L₂‖ ≤ M := max_le
    ((norm_phaseCLM_imag_le η₁).trans (by dsimp only [M]; nlinarith))
    ((norm_phaseCLM_imag_le η₂).trans (by dsimp only [M]; nlinarith))
  have hR_ge (η : Fin m → Momentum) (hηB : ‖η‖ ≤ B) : 3 * ∑ k : Fin m, η k 0 ≤ R := by
    have hsum : ∑ k : Fin m, η k 0 ≤ (m : ℝ) * B := by
      calc ∑ k : Fin m, η k 0 ≤ ∑ _k : Fin m, B := Finset.sum_le_sum fun k _ => by
            have habs : |η k 0| ≤ ‖η‖ := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm (η k) 0).trans (norm_le_pi_norm η k)
            exact (le_abs_self _).trans (habs.trans hηB)
        _ = (m : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [R]; linarith
  refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
  have hdiff_fn : (⇑(coneExpSchwartz η₁ hη₁ ψ - coneExpSchwartz η₂ hη₂ ψ) : (Fin m → Momentum) → ℂ) =
      fun q => ψ₀ q * (Complex.exp (L₁ q) - Complex.exp (L₂ q)) := funext fun q => by
    change coneExpSchwartz η₁ hη₁ ψ q - coneExpSchwartz η₂ hη₂ ψ q = _
    rw [coneExpSchwartz_apply, coneExpSchwartz_apply]
    have hψ₀q : ψ₀ q = coneCutoff m q * ψ q := by
      dsimp only [ψ₀]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]
    rw [hψ₀q]; dsimp only [L₁, L₂]; ring
  by_cases hp : p ∈ tsupport (coneCutoff m)
  · rw [hdiff_fn]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (ψ₀.smooth ⊤)
      ((contDiff_cexp_real.comp L₁.contDiff).sub (contDiff_cexp_real.comp L₂.contDiff))
      p (n := N) (WithTop.coe_le_coe.mpr le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p).re ≤ R := fun t ht => by
      have hre : (((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p).re = (1 - t) * (L₂ p).re + t * (L₁ p).re := by
        simp [Complex.mul_re]
      rw [hre]
      have h1 : (L₁ p).re ≤ R := (phaseCLM_imag_re_le hη₁ hp).trans (hR_ge η₁ hB₁)
      have h2 : (L₂ p).re ≤ R := (phaseCLM_imag_re_le hη₂ hp).trans (hR_ge η₂ hB₂)
      nlinarith [ht.1, ht.2]
    have hsub := norm_iteratedFDeriv_cexp_sub_le (N - i) (L₁ := L₁) (L₂ := L₂) (p := p) (R := R) hseg
    have hsub2 : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (L₁ q) - Complex.exp (L₂ q)) p‖ ≤
        (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R * (4 * (m : ℝ)) * ‖η₁ - η₂‖ := by
      refine hsub.trans ?_
      have hpow1 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hM_ge (N - i)
      have hpow2 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hM_ge (N - i - 1)
      have hsum_le : (max ‖L₁‖ ‖L₂‖) ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * (max ‖L₁‖ ‖L₂‖) ^ (N - i - 1) ≤
          M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow1 (norm_nonneg p)) (mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _))
      calc _ ≤ (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R * (4 * (m : ℝ) * ‖η₁ - η₂‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le) hLdiff
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
          ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (L₁ q) - Complex.exp (L₂ q)) p‖)
        ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
          ((M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R * (4 * (m : ℝ)) * ‖η₁ - η₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub2 (by positivity))
            (pow_nonneg (norm_nonneg p) K)
      _ = (N.choose i : ℝ) * (M ^ (N - i) * (‖p‖ ^ (K + 1) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖) +
            ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖)) *
            Real.exp R * (4 * (m : ℝ)) * ‖η₁ - η₂‖ := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 1) i ψ₀ p) (by positivity))
              (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K i ψ₀ p) (by positivity)))
              (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)) (norm_nonneg _)
  · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
    have hev : (⇑(coneExpSchwartz η₁ hη₁ ψ - coneExpSchwartz η₂ hη₂ ψ) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p]
        fun _ => (0 : ℂ) := by
      rw [hdiff_fn]
      exact Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
        have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
        have hψ0 : ψ₀ q = 0 := by
          dsimp only [ψ₀]
          rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul, h0, zero_mul]
        dsimp only; rw [hψ0, zero_mul]
    rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (norm_nonneg _)

lemma zero_mem_closedForwardCone_wt : (0 : Momentum) ∈ Spacetime.WightmanTube.ClosedForwardCone :=
  ⟨le_rfl, by simp [minkowskiQuad]⟩

lemma forwardCone_mem_closedForwardCone_wt {v : Momentum}
    (hv : v ∈ Spacetime.WightmanTube.ForwardCone) :
    v ∈ Spacetime.WightmanTube.ClosedForwardCone :=
  ⟨hv.1.le, hv.2.le⟩

/-- Distributional pairing of `T` with the imaginary shift `η ∈ (ClosedForwardCone)^m`:
`T (ℱ⁻¹ (coneCutoff * exp (phaseCLM (I • ofRealConfig η)) * ℱ φ))`. -/
def tubeLaplaceEtaVal {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    (η : Fin m → Momentum) (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (φ : SchwartzConfig m) : ℂ :=
  T ((nPointMinkFourierPosCLE m).symm (coneExpSchwartz η hη (nPointMinkFourierPosCLE m φ)))

lemma tubeLaplaceEtaVal_zero {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) (φ : SchwartzConfig m) :
    tubeLaplaceEtaVal T 0 (fun _ => zero_mem_closedForwardCone_wt) φ = T φ := by
  unfold tubeLaplaceEtaVal
  have heq : coneExpSchwartz 0 (fun _ => zero_mem_closedForwardCone_wt) (nPointMinkFourierPosCLE m φ) =
      SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m φ) := by
    ext p
    rw [coneExpSchwartz_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]
    have h0 : phaseCLM (I • ofRealConfig (0 : Fin m → Momentum)) p = 0 := by
      change I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec 0) = 0
      simp [minkowskiBilinC, ofRealVec]
    rw [h0, Complex.exp_zero, mul_one]
  rw [heq]; unfold coneCutoff
  rw [temperedDist_fourier_eq_cutoff hsupp zero_lt_one (nPointMinkFourierPosCLE m φ)]
  simp

lemma tubeLaplaceEtaVal_eq_integral {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    {η : Fin m → Momentum} (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone)
    (φ : SchwartzConfig m) :
    tubeLaplaceEtaVal T η (fun k => forwardCone_mem_closedForwardCone_wt (hη k)) φ =
      ∫ x : Fin m → Momentum,
        φ x * tubeLaplace m T (ofRealConfig x + I • ofRealConfig η) := by
  have h1 := temperedLaplace_schwartz_pairing T hη zero_lt_one φ
  simp only [Complex.ofReal_one, one_mul] at h1
  unfold tubeLaplace; rw [h1]; unfold tubeLaplaceEtaVal
  congr 2; ext p
  rw [coneExpSchwartz_apply, SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m φ).hasTemperateGrowth,
    smul_eq_mul, laplaceSchwartz_apply]; ring

/-- Continuity of `tubeLaplaceEtaVal T` in `η ∈ (ClosedForwardCone)^m`. -/
theorem tendsto_tubeLaplaceEtaVal {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    (φ : SchwartzConfig m) {η₀ : Fin m → Momentum}
    (hη₀ : ∀ k, η₀ k ∈ Spacetime.WightmanTube.ClosedForwardCone)
    {α : Type*} {l : Filter α} {η : α → Fin m → Momentum}
    (hη : ∀ a, ∀ k, η a k ∈ Spacetime.WightmanTube.ClosedForwardCone) (hlim : Tendsto η l (𝓝 η₀)) :
    Tendsto (fun a => tubeLaplaceEtaVal T (η a) (hη a) φ) l (𝓝 (tubeLaplaceEtaVal T η₀ hη₀ φ)) := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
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
  let B : ℝ := ‖η₀‖ + 1
  choose C_kn hCkn_nn hCkn using fun kn : ℕ × ℕ =>
    seminorm_coneExpSchwartz_sub_le (nPointMinkFourierPosCLE m φ) B (by positivity) kn.1 kn.2
  let K_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, C_kn kn
  rw [Metric.tendsto_nhds]
  intro r hr
  have hlt : Tendsto (fun a => ‖η a - η₀‖) l (𝓝 0) := by
    simpa [dist_eq_norm] using hlim.dist (tendsto_const_nhds (x := η₀))
  have hev1 : ∀ᶠ a in l, ‖η a - η₀‖ < 1 := (tendsto_order.mp hlt).2 1 zero_lt_one
  have hev2 : ∀ᶠ a in l, ‖η a - η₀‖ < r / (K_tot + 1) :=
    (tendsto_order.mp hlt).2 (r / (K_tot + 1)) (div_pos hr (by
      have : 0 ≤ K_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun _ _ => hCkn_nn _)
      linarith))
  filter_upwards [hev1, hev2] with a ha1 ha2
  rw [dist_eq_norm]
  have hηa_B : ‖η a‖ ≤ B := by
    have htri : ‖η a‖ ≤ ‖η a - η₀‖ + ‖η₀‖ := by simpa [sub_add_cancel] using norm_add_le (η a - η₀) η₀
    dsimp only [B]; linarith
  have hη0_B : ‖η₀‖ ≤ B := by dsimp only [B]; linarith
  change ‖T_hat (coneExpSchwartz (η a) (hη a) (nPointMinkFourierPosCLE m φ)) -
      T_hat (coneExpSchwartz η₀ hη₀ (nPointMinkFourierPosCLE m φ))‖ < r
  rw [← map_sub]
  have hbd : ‖T_hat (coneExpSchwartz (η a) (hη a) (nPointMinkFourierPosCLE m φ) -
        coneExpSchwartz η₀ hη₀ (nPointMinkFourierPosCLE m φ))‖ ≤ K_tot * ‖η a - η₀‖ := by
    refine (hT_sum _).trans ?_
    calc (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 _
        ≤ (C_T : ℝ) * ∑ kn ∈ s, C_kn kn * ‖η a - η₀‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn _ => hCkn kn (hη a) hη₀ hηa_B hη0_B) C_T.coe_nonneg
      _ = K_tot * ‖η a - η₀‖ := by rw [← Finset.sum_mul]; dsimp only [K_tot]; ring
  have hKnn : 0 ≤ K_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun _ _ => hCkn_nn _)
  calc _ ≤ K_tot * ‖η a - η₀‖ := hbd
    _ ≤ (K_tot + 1) * ‖η a - η₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K_tot + 1) * (r / (K_tot + 1)) := mul_lt_mul_of_pos_left ha2 (by linarith)
    _ = r := mul_div_cancel₀ r (by linarith)

/-- **Multi-Parameter Boundary Convergence:** For any filter along `η → η₀` with `η ∈ (ForwardCone)^m`
and `η₀ ∈ (ClosedForwardCone)^m`,
`∫ x, φ x * tubeLaplace m T (ofRealConfig x + I • ofRealConfig η) → tubeLaplaceEtaVal T η₀ hη₀ φ`. -/
theorem tendsto_tubeLaplace_schwartz_eta {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    (φ : SchwartzConfig m) {η₀ : Fin m → Momentum}
    (hη₀ : ∀ k, η₀ k ∈ Spacetime.WightmanTube.ClosedForwardCone)
    {α : Type*} {l : Filter α} {η : α → Fin m → Momentum}
    (hη : ∀ᶠ a in l, ∀ k, η a k ∈ Spacetime.WightmanTube.ForwardCone)
    (hlim : Tendsto η l (𝓝 η₀)) :
    Tendsto (fun a => ∫ x : Fin m → Momentum,
        φ x * tubeLaplace m T (ofRealConfig x + I • ofRealConfig (η a)))
      l (𝓝 (tubeLaplaceEtaVal T η₀ hη₀ φ)) := by
  let η' (a : α) : Fin m → Momentum :=
    if ∀ k, η a k ∈ Spacetime.WightmanTube.ClosedForwardCone then η a else η₀
  have hη'_mem (a : α) : ∀ k, η' a k ∈ Spacetime.WightmanTube.ClosedForwardCone := fun k => by
    dsimp only [η']; split_ifs with h
    · exact h k
    · exact hη₀ k
  have hlim' : Tendsto η' l (𝓝 η₀) := hlim.congr' (hη.mono fun a ha => by
    dsimp only [η']; rw [if_pos fun k => forwardCone_mem_closedForwardCone_wt (ha k)])
  refine (tendsto_tubeLaplaceEtaVal T φ hη₀ hη'_mem hlim').congr' (hη.mono fun a ha => ?_)
  have h1 := tubeLaplaceEtaVal_eq_integral T ha φ
  have hη'_eq : η' a = η a := by dsimp only [η']; exact if_pos fun k => forwardCone_mem_closedForwardCone_wt (ha k)
  have hval_eq : tubeLaplaceEtaVal T (η' a) (hη'_mem a) φ =
      tubeLaplaceEtaVal T (η a) (fun k => forwardCone_mem_closedForwardCone_wt (ha k)) φ := by
    unfold tubeLaplaceEtaVal; congr 2; ext p
    rw [coneExpSchwartz_apply, coneExpSchwartz_apply, hη'_eq]
  rw [hval_eq, h1]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
