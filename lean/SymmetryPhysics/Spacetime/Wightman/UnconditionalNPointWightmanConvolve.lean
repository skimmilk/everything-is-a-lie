/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanBoundary
import SymmetryPhysics.Spacetime.Wightman.TubeHolomorphy4D

/-!
# Convolution-Regularized Forward-Tube Laplace Transform

Given any tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ` and any Schwartz mollifier
`ρ : SchwartzConfig m`, this module constructs the convolution-regularized forward-tube Laplace
transform `convolvedLaplace m T ρ` on `ClosedForwardTube m` and proves:
1. **Holomorphy on `ForwardTube m`** (`differentiableOn_convolvedLaplace`), reducing to
   `differentiableOn_temperedLaplace` for the Fourier-multiplied tempered distribution `T_ρ`.
2. **Continuity on `ClosedForwardTube m`** (`continuousOn_convolvedLaplace`).
3. **Real boundary value equals convolution** (`convolvedLaplace_ofRealConfig`) when `T` has
   forward-cone distributional Fourier support (`HasForwardConeFourierSupport m T`).
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Complex

noncomputable section

/-- The Minkowski bilinear pairing of two vectors in the closed forward light cone is nonnegative. -/
lemma minkowskiBilin_nonneg_of_closedForwardCone {u v : Momentum}
    (hu : u ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (hv : v ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    0 ≤ minkowskiBilin u v := by
  have hu0 : 0 ≤ u 0 := hu.1
  have hv0 : 0 ≤ v 0 := hv.1
  have hu_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by
    have := hu.2; simp only [minkowskiQuad] at this; linarith
  have hv_sq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by
    have := hv.2; simp only [minkowskiQuad] at this; linarith
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hprod : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ (u 0 * v 0) ^ 2 :=
    hcs.trans ((mul_le_mul hu_sq hv_sq (by positivity) (by positivity)).trans_eq (by ring))
  have hle : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤ u 0 * v 0 := by nlinarith [mul_nonneg hu0 hv0]
  simp only [minkowskiBilin, minkDot]; linarith

/-- Upper bound on `(phaseCLM z p).re` for `z ∈ ClosedForwardTube m` and `p ∈ tsupport (coneCutoff m)`. -/
lemma phaseCLM_re_le_of_closedForwardTube {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ ClosedForwardTube m) {p : Fin m → Momentum}
    (hp : p ∈ tsupport (coneCutoff m)) :
    (phaseCLM z p).re ≤ 3 * (m : ℝ) * ‖z‖ := by
  have hclosed : IsClosed { q : Fin m → Momentum | (phaseCLM z q).re ≤ 3 * (m : ℝ) * ‖z‖ } :=
    isClosed_le (Complex.continuous_re.comp (phaseCLM z).continuous) continuous_const
  refine closure_minimal (fun q hq => ?_) hclosed hp
  change (phaseCLM z q).re ≤ 3 * (m : ℝ) * ‖z‖
  have hall : ∀ k : Fin m, coneCutoff1 1 (q k) ≠ 0 := fun k hk => hq (by
    unfold coneCutoff coneCutoffScale
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
  have hre : (phaseCLM z q).re = -∑ k : Fin m, minkowskiBilin (q k) (imVec (z k)) := by
    change (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (q k)) (z k)).re = _
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec, imVec]
  rw [hre, neg_le]
  calc -(3 * (m : ℝ) * ‖z‖)
      = ∑ _k : Fin m, (-(3 * ‖z‖)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ k : Fin m, minkowskiBilin (q k) (imVec (z k)) := Finset.sum_le_sum fun k _ => by
        have hshift := add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero zero_lt_one (hall k)
        have hnn := minkowskiBilin_nonneg_of_closedForwardCone hshift (hz k)
        have hexp : minkowskiBilin (q k + ![3 * 1, 0, 0, 0]) (imVec (z k)) =
            minkowskiBilin (q k) (imVec (z k)) + 3 * imVec (z k) 0 := by
          simp [minkowskiBilin, minkDot]; ring
        have him_le : imVec (z k) 0 ≤ ‖z‖ := by
          have h1 : |imVec (z k) 0| ≤ ‖z k 0‖ := by simpa [imVec] using Complex.abs_im_le_norm (z k 0)
          exact (le_abs_self _).trans (h1.trans ((norm_le_pi_norm (z k) 0).trans (norm_le_pi_norm z k)))
        linarith

/-- Reflection `y ↦ ρ (-y)` on `SchwartzConfig m`. -/
def negSchwartz (m : ℕ) (ρ : SchwartzConfig m) : SchwartzConfig m :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Fin m → Momentum)).toContinuousLinearEquiv ρ

lemma negSchwartz_apply {m : ℕ} (ρ : SchwartzConfig m) (x : Fin m → Momentum) :
    negSchwartz m ρ x = ρ (-x) := rfl

/-- Reflected translation `y ↦ ρ (x - y)` as a `SchwartzConfig m`. -/
def shiftNegSchwartz {m : ℕ} (x : Fin m → Momentum) (ρ : SchwartzConfig m) : SchwartzConfig m :=
  { toFun := fun y => ρ (x - y)
    smooth' := (ρ.smooth ⊤).comp (contDiff_const.sub contDiff_id)
    decay' := fun k n => by
      obtain ⟨C, hC⟩ := ρ.decay' k n
      obtain ⟨C₀, hC₀⟩ := ρ.decay' 0 n
      refine ⟨(2 : ℝ) ^ k * (‖x‖ ^ k * max C₀ 0 + max C 0), fun y => ?_⟩
      let negE : (Fin m → Momentum) ≃ₗᵢ[ℝ] (Fin m → Momentum) := LinearIsometryEquiv.neg ℝ
      have hcomp : (fun z => ρ (x - z)) = (fun w => ρ (x + w)) ∘ ⇑negE := by
        ext z; simp [negE, sub_eq_add_neg]
      have hnorm_der : ‖iteratedFDeriv ℝ n (fun z => ρ (x - z)) y‖ = ‖iteratedFDeriv ℝ n ρ (x - y)‖ := by
        rw [hcomp, negE.norm_iteratedFDeriv_comp_right (fun w => ρ (x + w)) y n,
          iteratedFDeriv_comp_add_left]
        simp [negE, sub_eq_add_neg]
      rw [hnorm_der]
      have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by have := norm_sub_le x (x - y); simpa using this
      have hpow : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * (‖x‖ ^ k + ‖x - y‖ ^ k) := by
        have hmax : ‖x‖ + ‖x - y‖ ≤ 2 * max ‖x‖ ‖x - y‖ := by
          linarith [le_max_left ‖x‖ ‖x - y‖, le_max_right ‖x‖ ‖x - y‖]
        have h1 := (pow_le_pow_left₀ (norm_nonneg y) (hy_le.trans hmax) k).trans_eq (mul_pow 2 _ k)
        rcases le_total ‖x‖ ‖x - y‖ with h | h
        · rw [max_eq_right h] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (norm_nonneg x) k)) (by positivity))
        · rw [max_eq_left h] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg (x - y)) k)) (by positivity))
      calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n ρ (x - y)‖
          ≤ (2 : ℝ) ^ k * (‖x‖ ^ k + ‖x - y‖ ^ k) * ‖iteratedFDeriv ℝ n ρ (x - y)‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ k * (‖x‖ ^ k * (‖x - y‖ ^ 0 * ‖iteratedFDeriv ℝ n ρ (x - y)‖) +
              ‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n ρ (x - y)‖) := by rw [pow_zero, one_mul]; ring
        _ ≤ (2 : ℝ) ^ k * (‖x‖ ^ k * max C₀ 0 + max C 0) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left ((hC₀ (x - y)).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg x) k))
              ((hC (x - y)).trans (le_max_left _ _))) (by positivity) }

lemma shiftNegSchwartz_apply {m : ℕ} (x y : Fin m → Momentum) (ρ : SchwartzConfig m) :
    shiftNegSchwartz x ρ y = ρ (x - y) := rfl

/-- Fourier transform of `y ↦ ρ (x - y)` equals `exp(i ∑ p_k · x_k) * F₊(y ↦ ρ(-y))(p)`. -/
lemma nPointMinkFourierPosCLE_shiftNegSchwartz {m : ℕ} (x : Fin m → Momentum) (ρ : SchwartzConfig m)
    (p : Fin m → Momentum) :
    nPointMinkFourierPosCLE m (shiftNegSchwartz x ρ) p =
      Complex.exp (phaseCLM (ofRealConfig x) p) * nPointMinkFourierPosCLE m (negSchwartz m ρ) p := by
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  rw [← integral_const_mul]
  let f : (Fin m → Momentum) → ℂ := fun y =>
    shiftNegSchwartz x ρ y * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (y k) : ℂ))
  change ∫ y, f y = _
  rw [← MeasureTheory.integral_add_left_eq_self f x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only [f]
  rw [shiftNegSchwartz_apply, negSchwartz_apply, sub_add_cancel_left]
  have hphase : Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) ((x + v) k) : ℂ)) =
      Complex.exp (phaseCLM (ofRealConfig x) p) *
        Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (v k) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    change I * ∑ k : Fin m, (minkowskiBilin (p k) (x k + v k) : ℂ) =
      I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (ofRealVec (x k)) +
        I * ∑ k : Fin m, (minkowskiBilin (p k) (v k) : ℂ)
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec]; ring
  rw [hphase]; ring

/-- Regularized Fourier-Laplace test function on `ClosedForwardTube m`. -/
def regLaplaceSchwartz (m : ℕ) (ρ : SchwartzConfig m) (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ ClosedForwardTube m) : SchwartzConfig m :=
  let ψ : SchwartzConfig m :=
    SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m (negSchwartz m ρ))
  { toFun := fun p => ψ p * Complex.exp (phaseCLM z p)
    smooth' := (ψ.smooth ⊤).mul (contDiff_cexp_real.comp (phaseCLM z).contDiff)
    decay' := fun k n => by
      let R : ℝ := 3 * (m : ℝ) * ‖z‖
      refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖phaseCLM z‖ ^ (n - i) * Real.exp R * SchwartzMap.seminorm ℂ k i ψ, fun p => ?_⟩
      by_cases hp : p ∈ tsupport (coneCutoff m)
      · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (ψ.smooth ⊤)
          (contDiff_cexp_real.comp (phaseCLM z).contDiff) p (n := n) (WithTop.coe_le_coe.mpr le_top)
        refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hexp_der := norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM z) (n - i) p
        have hexp_re : ‖Complex.exp (phaseCLM z p)‖ ≤ Real.exp R := by
          rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (phaseCLM_re_le_of_closedForwardTube hz hp)
        calc ‖p‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ p‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun q => Complex.exp (phaseCLM z q)) p‖)
            ≤ ‖p‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ p‖ *
              (‖phaseCLM z‖ ^ (n - i) * Real.exp R)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hexp_der.trans (mul_le_mul_of_nonneg_left hexp_re (by positivity)))
                (by positivity)) (pow_nonneg (norm_nonneg p) k)
          _ = (n.choose i : ℝ) * ‖phaseCLM z‖ ^ (n - i) * Real.exp R *
                (‖p‖ ^ k * ‖iteratedFDeriv ℝ i ψ p‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k i ψ p) (by positivity)
      · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
        have hev : (fun q => ψ q * Complex.exp (phaseCLM z q)) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
            have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
            have hψ0 : ψ q = 0 := by
              dsimp only [ψ]
              rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul, h0, zero_mul]
            dsimp only; rw [hψ0, zero_mul]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => by positivity }

lemma regLaplaceSchwartz_apply {m : ℕ} (ρ : SchwartzConfig m) (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ ClosedForwardTube m) (p : Fin m → Momentum) :
    regLaplaceSchwartz m ρ z hz p =
      coneCutoff m p * nPointMinkFourierPosCLE m (negSchwartz m ρ) p * Complex.exp (phaseCLM z p) := by
  change (SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m (negSchwartz m ρ))) p *
    Complex.exp (phaseCLM z p) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]

/-- The convolution-regularized forward-tube Laplace transform on `ClosedForwardTube m`. -/
def convolvedLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) (ρ : SchwartzConfig m)
    (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  open Classical in
  if hz : z ∈ ClosedForwardTube m then
    T ((nPointMinkFourierPosCLE m).symm (regLaplaceSchwartz m ρ z hz))
  else 0

/-- **Holomorphy of `convolvedLaplace` on `ForwardTube m`.** -/
theorem differentiableOn_convolvedLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ)
    (ρ : SchwartzConfig m) :
    DifferentiableOn ℂ (convolvedLaplace m T ρ) (Spacetime.WightmanTube.ForwardTube m) := by
  let T_ρ : SchwartzConfig m →L[ℂ] ℂ :=
    T.comp ((nPointMinkFourierPosCLE m).symm.toContinuousLinearMap.comp
      ((SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (negSchwartz m ρ))).comp
        (nPointMinkFourierPosCLE m).toContinuousLinearMap))
  refine (differentiableOn_temperedLaplace T_ρ).congr fun z hz => ?_
  have hz_cl : z ∈ ClosedForwardTube m := forwardTube_subset_closedForwardTube m hz
  rw [convolvedLaplace, dif_pos hz_cl, temperedLaplace, dif_pos hz]
  change T ((nPointMinkFourierPosCLE m).symm (regLaplaceSchwartz m ρ z hz_cl)) =
    T ((nPointMinkFourierPosCLE m).symm (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (negSchwartz m ρ))
      ((nPointMinkFourierPosCLE m) ((nPointMinkFourierPosCLE m).symm (laplaceSchwartz m z hz)))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  ext p
  rw [regLaplaceSchwartz_apply,
    SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m (negSchwartz m ρ)).hasTemperateGrowth,
    smul_eq_mul, laplaceSchwartz_apply]
  ring

/-- **Continuity of `convolvedLaplace` on `ClosedForwardTube m`.** -/
theorem continuousOn_convolvedLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ)
    (ρ : SchwartzConfig m) :
    ContinuousOn (convolvedLaplace m T ρ) (ClosedForwardTube m) := by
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
  let ψ : SchwartzConfig m :=
    SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m (negSchwartz m ρ))
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let R : ℝ := 3 * (m : ℝ) * (‖z₀‖ + 1)
  let M : ℝ := 4 * (m : ℝ) * (‖z₀‖ + 1)
  have hsem_lip (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z (hz : z ∈ ClosedForwardTube m), dist z z₀ < 1 →
      SchwartzMap.seminorm ℂ K N (regLaplaceSchwartz m ρ z hz - regLaplaceSchwartz m ρ z₀ hz₀) ≤
        B * ‖z - z₀‖ := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (M ^ (N - i) * SchwartzMap.seminorm ℂ (K + 1) i ψ +
          ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * SchwartzMap.seminorm ℂ K i ψ) *
        Real.exp R * (4 * (m : ℝ)),
      Finset.sum_nonneg fun _ _ => by positivity, fun z hz hdist => ?_⟩
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by rwa [dist_eq_norm] at hdist
      have h2 := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h2; linarith
    have hL_max : max ‖phaseCLM z‖ ‖phaseCLM z₀‖ ≤ M := max_le
      ((opNorm_phaseCLM_le z).trans (mul_le_mul_of_nonneg_left hz_norm (by positivity)))
      ((opNorm_phaseCLM_le z₀).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hL_diff : ‖phaseCLM z - phaseCLM z₀‖ ≤ 4 * (m : ℝ) * ‖z - z₀‖ := by
      rw [show phaseCLM z - phaseCLM z₀ = phaseCLM (z - z₀) by
        ext p
        change I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k) -
          I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z₀ k) =
          I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) ((z - z₀) k)
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [minkowskiBilinC, Pi.sub_apply]; ring]
      exact opNorm_phaseCLM_le (z - z₀)
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
    have hdiff_fn : (⇑(regLaplaceSchwartz m ρ z hz - regLaplaceSchwartz m ρ z₀ hz₀) :
        (Fin m → Momentum) → ℂ) =
        fun q => ψ q * (Complex.exp (phaseCLM z q) - Complex.exp (phaseCLM z₀ q)) := by
      funext q
      change regLaplaceSchwartz m ρ z hz q - regLaplaceSchwartz m ρ z₀ hz₀ q = _
      rw [regLaplaceSchwartz_apply, regLaplaceSchwartz_apply]
      have hψq : ψ q = coneCutoff m q * nPointMinkFourierPosCLE m (negSchwartz m ρ) q := by
        dsimp only [ψ]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]
      rw [hψq]; ring
    by_cases hp : p ∈ tsupport (coneCutoff m)
    · rw [hdiff_fn]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (ψ.smooth ⊤)
        ((contDiff_cexp_real.comp (phaseCLM z).contDiff).sub (contDiff_cexp_real.comp (phaseCLM z₀).contDiff))
        p (n := N) (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (((1 - t : ℝ) : ℂ) * phaseCLM z₀ p + (t : ℂ) * phaseCLM z p).re ≤ R := by
        intro t ht
        have hre : (((1 - t : ℝ) : ℂ) * phaseCLM z₀ p + (t : ℂ) * phaseCLM z p).re =
            (1 - t) * (phaseCLM z₀ p).re + t * (phaseCLM z p).re := by simp [Complex.mul_re]
        rw [hre]
        have h1 : (phaseCLM z₀ p).re ≤ R :=
          (phaseCLM_re_le_of_closedForwardTube hz₀ hp).trans (by dsimp only [R]; nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have h2 : (phaseCLM z p).re ≤ R :=
          (phaseCLM_re_le_of_closedForwardTube hz hp).trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
        nlinarith [ht.1, ht.2]
      have hsub := norm_iteratedFDeriv_cexp_sub_le (N - i) (L₁ := phaseCLM z) (L₂ := phaseCLM z₀) (p := p) (R := R) hseg
      have h1 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hL_max (N - i)
      have h2 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hL_max (N - i - 1)
      have hsub2 : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q) - Complex.exp (phaseCLM z₀ q)) p‖ ≤
          (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R * (4 * (m : ℝ)) * ‖z - z₀‖ := by
        refine hsub.trans ?_
        have hsum_le : max ‖phaseCLM z‖ ‖phaseCLM z₀‖ ^ (N - i) * ‖p‖ +
            ((N - i : ℕ) : ℝ) * max ‖phaseCLM z‖ ‖phaseCLM z₀‖ ^ (N - i - 1) ≤
            M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg p)) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        calc _ ≤ (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R *
              (4 * (m : ℝ) * ‖z - z₀‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le) hL_diff (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q) - Complex.exp (phaseCLM z₀ q)) p‖)
          ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ p‖ *
            ((M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R * (4 * (m : ℝ)) * ‖z - z₀‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub2 (by positivity)) (pow_nonneg (norm_nonneg p) K)
        _ = (N.choose i : ℝ) * (M ^ (N - i) * (‖p‖ ^ (K + 1) * ‖iteratedFDeriv ℝ i ψ p‖) +
              ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ p‖)) *
              Real.exp R * (4 * (m : ℝ)) * ‖z - z₀‖ := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 1) i ψ p) (by positivity))
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K i ψ p) (by positivity)))
                (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)) (norm_nonneg _)
    · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
      have hev : (⇑(regLaplaceSchwartz m ρ z hz - regLaplaceSchwartz m ρ z₀ hz₀) :
          (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
          have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
          have hψ0 : ψ q = 0 := by
            dsimp only [ψ]
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul, h0, zero_mul]
          change (⇑(regLaplaceSchwartz m ρ z hz - regLaplaceSchwartz m ρ z₀ hz₀)) q = 0
          rw [hdiff_fn]; dsimp only; rw [hψ0, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (norm_nonneg _)
  choose B hB_nn hB using hsem_lip
  let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B kn.1 kn.2
  have hB_tot_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hB_nn kn.1 kn.2)
  refine ⟨min 1 (ε / (B_tot + 1)), lt_min zero_lt_one (by positivity), fun z hz hdist => ?_⟩
  have hdist1 : dist z z₀ < 1 := hdist.trans_le (min_le_left _ _)
  have hdistε : ‖z - z₀‖ < ε / (B_tot + 1) := by rw [← dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
  rw [dist_eq_norm, convolvedLaplace, dif_pos hz, convolvedLaplace, dif_pos hz₀]
  change ‖T_hat (regLaplaceSchwartz m ρ z hz) - T_hat (regLaplaceSchwartz m ρ z₀ hz₀)‖ < ε
  rw [← map_sub]
  have hbd := (hT_sum _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun kn _ => hB kn.1 kn.2 z hz hdist1) C_T.coe_nonneg)
  rw [← Finset.sum_mul, ← mul_assoc] at hbd
  have hlt := (lt_div_iff₀ (by positivity : 0 < B_tot + 1)).mp hdistε
  calc ‖T_hat _‖ ≤ B_tot * ‖z - z₀‖ := hbd
    _ < ε := by nlinarith [norm_nonneg (z - z₀)]

/-- **Real Boundary Value of `convolvedLaplace`.** -/
theorem convolvedLaplace_ofRealConfig {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) (ρ : SchwartzConfig m) (x : Fin m → Momentum) :
    convolvedLaplace m T ρ (ofRealConfig x) = T (shiftNegSchwartz x ρ) := by
  have hx_cl : ofRealConfig x ∈ ClosedForwardTube m := ofRealConfig_mem_closedForwardTube x
  rw [convolvedLaplace, dif_pos hx_cl]
  have hreg_eq : regLaplaceSchwartz m ρ (ofRealConfig x) hx_cl =
      SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m (shiftNegSchwartz x ρ)) := by
    ext p
    rw [regLaplaceSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul,
      nPointMinkFourierPosCLE_shiftNegSchwartz]
    ring
  rw [hreg_eq]; unfold coneCutoff
  rw [temperedDist_fourier_eq_cutoff hsupp zero_lt_one, ContinuousLinearEquiv.symm_apply_apply]

end
end SymmetryPhysics.Spacetime.Wightman
