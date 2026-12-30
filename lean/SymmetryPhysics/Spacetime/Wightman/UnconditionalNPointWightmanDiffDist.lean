/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanSNAG
import SymmetryPhysics.Spacetime.Wightman.UnconditionalDynamicalCPT4DOp

/-!
# Difference-Variable Test Convolution & Unconditional SNAG Support for Tempered `n`-Point Vacuum Distributions

Constructs the canonical difference-variable test convolution `diffConvSchwartz f : SchwartzConfig m`
associated to an `(m + 1)`-tuple of 4D Schwartz test functions `f : Fin (m + 1) → TestFn4D` via its
closed-form Minkowski Fourier transform

  `F₊(diffConvSchwartz f)(p) = ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k)`

and proves:
1. **Exact Translation-to-Modulation & Reversal Laws**
   (`nPointMinkFourierPosCLE_diffConvSchwartz_trans`, `diffConvSchwartz_neg_rev`).
2. **Unconditional SNAG Forward-Cone Fourier Support (`snag_diffDist_fourierSupport`):**
   For ANY pure 4D Wightman field theory `F : PureWightmanField4D ρ H` and ANY tempered
   difference-variable distribution `W_diff : SchwartzConfig m →L[ℂ] ℂ` representing the
   `(m + 1)`-point vacuum expectation value on `diffConvSchwartz f`, `W_diff` automatically
   satisfies `HasForwardConeFourierSupport m W_diff` directly from the SNAG momentum PVM
   (zero positive-measure spectral-density hypothesis and zero separate continuity/growth axioms).
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Dual Difference-Momentum CLM and `diffConvSchwartz` -/

/-- The dual difference-momentum map `p ↦ diffMom m p` as a continuous `ℝ`-linear map. -/
def diffMomCLM (m : ℕ) : (Fin m → Momentum) →L[ℝ] (Fin (m + 1) → Momentum) :=
  LinearMap.toContinuousLinearMap
    { toFun := diffMom m
      map_add' := fun p q => by
        funext k; by_cases h1 : 0 < k.1 <;> by_cases h2 : k.1 < m <;> simp [diffMom, h1, h2] <;> abel
      map_smul' := fun c p => by
        funext k; by_cases h1 : 0 < k.1 <;> by_cases h2 : k.1 < m <;> simp [diffMom, h1, h2, smul_sub] }

private lemma diffMom_telescope' {m : ℕ} (p : Fin m → Momentum) :
    ∀ r (hr : r < m), ∑ k : Fin (m + 1), (if k.1 ≤ r then diffMom m p k else 0) = -p ⟨r, hr⟩
  | 0, hr => by
    have h0 (k : Fin (m + 1)) : (if k.1 ≤ 0 then diffMom m p k else 0) = if k = 0 then diffMom m p 0 else 0 := by
      by_cases hk : k = 0
      · subst hk; simp
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk (Fin.ext (by simpa using h)))
        rw [if_neg (by omega), if_neg hk]
    simp_rw [h0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diffMom, Fin.val_zero, hr, ↓reduceDIte,
      lt_self_iff_false, zero_sub]
  | r + 1, hr => by
    have hsplit (k : Fin (m + 1)) : (if k.1 ≤ r + 1 then diffMom m p k else 0) =
        (if k.1 ≤ r then diffMom m p k else 0) +
          if k = ⟨r + 1, by omega⟩ then diffMom m p ⟨r + 1, by omega⟩ else 0 := by
      by_cases hk : k = ⟨r + 1, by omega⟩
      · subst hk; simp
      · have hne : k.1 ≠ r + 1 := fun h => hk (Fin.ext h)
        by_cases hle : k.1 ≤ r
        · rw [if_pos (by omega), if_pos hle, if_neg hk, add_zero]
        · rw [if_neg (by omega), if_neg hle, if_neg hk, add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, diffMom_telescope' p r (by omega)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diffMom, hr, ↓reduceDIte,
      Nat.succ_pos, Nat.add_sub_cancel]
    abel

/-- `diffMomCLM m` is bounded below: `‖p‖ ≤ (m + 1) * ‖diffMomCLM m p‖`. -/
lemma norm_le_mul_diffMomCLM {m : ℕ} (p : Fin m → Momentum) :
    ‖p‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖diffMomCLM m p‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mpr fun j => ?_
  rw [← norm_neg, ← diffMom_telescope' p j.1 j.2]
  calc ‖∑ k : Fin (m + 1), (if k.1 ≤ j.1 then diffMom m p k else 0)‖
      ≤ ∑ k : Fin (m + 1), ‖if k.1 ≤ j.1 then diffMom m p k else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (m + 1), ‖diffMomCLM m p‖ := Finset.sum_le_sum fun k _ => by
        split_ifs
        · exact norm_le_pi_norm (diffMomCLM m p) k
        · rw [norm_zero]; exact norm_nonneg _
    _ = ((m + 1 : ℕ) : ℝ) * ‖diffMomCLM m p‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The momentum-space product `p ↦ ∏ k, minkFourierPos (f k) (diffMom m p k)` as a
`SchwartzConfig m`. -/
def dualDiffProdFourier {m : ℕ} (f : Fin (m + 1) → TestFn4D) : SchwartzConfig m :=
  let Φ : SchwartzConfig (m + 1) := nPointMinkFourierPosCLE (m + 1) (prodSchwartz f)
  { toFun := fun p => Φ (diffMomCLM m p)
    smooth' := (Φ.smooth ⊤).comp (diffMomCLM m).contDiff
    decay' := fun K N => by
      refine ⟨((m + 1 : ℕ) : ℝ) ^ K * ‖diffMomCLM m‖ ^ N * SchwartzMap.seminorm ℂ K N Φ, fun p => ?_⟩
      have hcomp : ‖iteratedFDeriv ℝ N (fun q => Φ (diffMomCLM m q)) p‖ ≤
          ‖iteratedFDeriv ℝ N Φ (diffMomCLM m p)‖ * ‖diffMomCLM m‖ ^ N := by
        rw [show (fun q => Φ (diffMomCLM m q)) = ⇑Φ ∘ ⇑(diffMomCLM m) from rfl,
          (diffMomCLM m).iteratedFDeriv_comp_right (n := (N : ℕ∞))
            ((Φ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow : ‖p‖ ^ K ≤ ((m + 1 : ℕ) : ℝ) ^ K * ‖diffMomCLM m p‖ ^ K :=
        (pow_le_pow_left₀ (norm_nonneg p) (norm_le_mul_diffMomCLM p) K).trans_eq (mul_pow _ _ K)
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => Φ (diffMomCLM m q)) p‖
          ≤ (((m + 1 : ℕ) : ℝ) ^ K * ‖diffMomCLM m p‖ ^ K) *
              (‖iteratedFDeriv ℝ N Φ (diffMomCLM m p)‖ * ‖diffMomCLM m‖ ^ N) :=
            mul_le_mul hpow hcomp (norm_nonneg _) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) ^ K * ‖diffMomCLM m‖ ^ N *
              (‖diffMomCLM m p‖ ^ K * ‖iteratedFDeriv ℝ N Φ (diffMomCLM m p)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K N Φ (diffMomCLM m p)) (by positivity) }

lemma dualDiffProdFourier_apply {m : ℕ} (f : Fin (m + 1) → TestFn4D) (p : Fin m → Momentum) :
    dualDiffProdFourier f p = ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k) := by
  change nPointMinkFourierPosCLE (m + 1) (prodSchwartz f) (diffMom m p) = _
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]

/-- Canonical difference-variable test convolution `diffConvSchwartz f : SchwartzConfig m`. -/
def diffConvSchwartz {m : ℕ} (f : Fin (m + 1) → TestFn4D) : SchwartzConfig m :=
  (nPointMinkFourierPosCLE m).symm (dualDiffProdFourier f)

lemma nPointMinkFourierPosCLE_diffConvSchwartz {m : ℕ} (f : Fin (m + 1) → TestFn4D)
    (p : Fin m → Momentum) :
    nPointMinkFourierPosCLE m (diffConvSchwartz f) p =
      ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k) := by
  unfold diffConvSchwartz
  rw [ContinuousLinearEquiv.apply_symm_apply, dualDiffProdFourier_apply]

/-- Translating test functions by `a : Fin (m + 1) → Momentum` modulates `F₊(diffConvSchwartz f)`
by the difference shifts `ξ_j = a_{j+1} - a_j`. -/
lemma nPointMinkFourierPosCLE_diffConvSchwartz_trans {m : ℕ} (f : Fin (m + 1) → TestFn4D)
    (a : Fin (m + 1) → Momentum) :
    nPointMinkFourierPosCLE m
        (diffConvSchwartz fun k => poincareTestAct (poincareTrans (a k)) (f k)) =
      modulateSchwartz (nPointMinkFourierPosCLE m (diffConvSchwartz f))
        (fun j : Fin m => a j.succ - a j.castSucc) := by
  ext p
  rw [nPointMinkFourierPosCLE_diffConvSchwartz, modulateSchwartz_apply,
    nPointMinkFourierPosCLE_diffConvSchwartz]
  have h1 (k : Fin (m + 1)) :
      minkFourierPos (poincareTestAct (poincareTrans (a k)) (f k)) (diffMom m p k) =
        Complex.exp (I * (minkowskiBilin (diffMom m p k) (a k) : ℂ)) *
          minkFourierPos (f k) (diffMom m p k) := by
    unfold minkFourierPos
    rw [← integral_const_mul]
    have hact (x : Momentum) : poincareTestAct (poincareTrans (a k)) (f k) x = f k (x - a k) := by
      simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
    simp_rw [hact]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x => f k (x - a k) * Complex.exp (I * (minkDot (diffMom m p k) x : ℂ))) (a k)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only; rw [add_sub_cancel_right]
    have hadd : Complex.exp (I * (minkDot (diffMom m p k) (u + a k) : ℂ)) =
        Complex.exp (I * (minkowskiBilin (diffMom m p k) (a k) : ℂ)) *
          Complex.exp (I * (minkDot (diffMom m p k) u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp [minkowskiBilin, minkDot]; ring
    rw [hadd]; ring
  simp_rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
  congr 1; congr 1
  change I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (a k) : ℂ) =
    I * ∑ j : Fin m, minkowskiBilinC (ofRealVec (p j)) (ofRealVec (a j.succ - a j.castSucc))
  congr 1
  have hsum := congrArg Complex.ofReal (sum_minkowskiBilin_diffMom p a)
  simp only [Complex.ofReal_sum] at hsum
  rw [hsum]; refine Finset.sum_congr rfl fun j _ => ?_
  simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec]

/-- Negating and reversing an `(m + 1)`-tuple of test functions reverses `diffConvSchwartz f`. -/
lemma diffConvSchwartz_neg_rev {m : ℕ} (f : Fin (m + 1) → TestFn4D) :
    diffConvSchwartz (fun k : Fin (m + 1) =>
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))) =
      revSchwartz m (diffConvSchwartz f) := by
  apply (nPointMinkFourierPosCLE m).injective
  ext p
  rw [nPointMinkFourierPosCLE_diffConvSchwartz, nPointMinkFourierPosCLE_revSchwartz,
    revSchwartz_apply, nPointMinkFourierPosCLE_diffConvSchwartz]
  have h1 (k : Fin (m + 1)) :
      minkFourierPos (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k)))
        (diffMom m p k) = minkFourierPos (f (Fin.rev k)) (-diffMom m p k) := by
    unfold minkFourierPos; rw [← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change f (Fin.rev k) (-(-x)) * _ = f (Fin.rev k) x * _
    rw [neg_neg]; congr 3; simp [minkDot]
  simp_rw [h1]
  refine (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) =>
    minkFourierPos (f (Fin.rev k)) (-diffMom m p k)).symm.trans
    (Finset.prod_congr rfl fun k _ => by simp only [Fin.revPerm_apply, Fin.rev_rev, neg_diffMom_rev])

lemma nPointMinkFourierPosCLE_diffConvSchwartz_gaussChi0_ne_zero {m : ℕ} (p : Fin m → Momentum) :
    nPointMinkFourierPosCLE m (diffConvSchwartz fun _ : Fin (m + 1) => gaussChi0) p ≠ 0 := by
  rw [nPointMinkFourierPosCLE_diffConvSchwartz]
  exact Finset.prod_ne_zero_iff.mpr fun k _ =>
    norm_ne_zero_iff.mp (norm_minkFourierPos_gaussChi0_pos (diffMom m p k)).ne'

/-! ### Section 2: Compact-Support Division & Radial Cutoff Approximation -/

private def divCompactSchwartz {m : ℕ} (η A : SchwartzConfig m)
    (hη : HasCompactSupport (η : (Fin m → Momentum) → ℂ))
    (hA : ∀ p, A p ≠ 0) : SchwartzConfig m :=
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p => (A p)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (((contDiffAt_inv (𝕜 := ℂ) (n := (⊤ : ℕ∞)) (hA p)).restrict_scalars ℝ).comp p (A.smooth ⊤).contDiffAt)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun p => η p / A p) := by
    simpa only [div_eq_mul_inv] using (η.smooth ⊤).mul hinv
  { toFun := fun p => η p / A p
    smooth' := hcd
    decay' := fun K N => by
      have hcont : Continuous fun p : Fin m → Momentum =>
          ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => η q / A q) p‖ :=
        (continuous_norm.pow K).mul ((hcd.continuous_iteratedFDeriv (m := N) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := hη.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun p => ?_⟩
      by_cases hp : p ∈ tsupport (η : (Fin m → Momentum) → ℂ)
      · have hbd := hC p hp
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg p) K) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · have hopen : IsOpen (tsupport (η : (Fin m → Momentum) → ℂ))ᶜ := isClosed_closure.isOpen_compl
        have hev : (fun q => η q / A q) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
            have h0 : η q = 0 := by by_contra hne; exact hq (subset_closure hne)
            dsimp only; rw [h0, zero_div]
        rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

private def radCutoff (m : ℕ) (R : ℝ) (p : Fin m → Momentum) : ℂ :=
  ((Real.smoothTransition (2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) : ℝ) : ℂ)

private lemma hasTemperateGrowth_radCutoff (m : ℕ) (R : ℝ) :
    Function.HasTemperateGrowth (radCutoff m R) := by
  have hsq : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin (m * 4)))).comp (eucConfigEquiv m).hasTemperateGrowth
  have hdiv : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) := by
    rw [show (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) =
      fun p => ‖eucConfigEquiv m p‖ ^ 2 * (R ^ 2)⁻¹ from funext fun p => div_eq_mul_inv _ _]
    exact hsq.mul (Function.HasTemperateGrowth.const (R ^ 2)⁻¹)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_smoothTransition.comp ((Function.HasTemperateGrowth.const 2).sub hdiv))

private lemma hasCompactSupport_radCutoff_smul {m : ℕ} (R : ℝ) (hR : 1 ≤ R) (ψ : SchwartzConfig m) :
    HasCompactSupport (⇑(SchwartzMap.smulLeftCLM ℂ (radCutoff m R) ψ) : (Fin m → Momentum) → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m * 4))) (Real.sqrt 2 * R)).image
      (eucConfigEquiv m).symm.continuous) ?_
  intro p hp
  have hcut_ne : radCutoff m R p ≠ 0 := fun h0 => hp (by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff m R), h0, zero_smul])
  have hpos : 0 < 2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 := by
    by_contra hle; push Not at hle
    exact hcut_ne (by simp [radCutoff, Real.smoothTransition.zero_of_nonpos hle])
  have hRpos : 0 < R := by linarith
  have hsq : ‖eucConfigEquiv m p‖ ^ 2 ≤ 2 * R ^ 2 := by
    have := (div_lt_iff₀ (pow_pos hRpos 2)).mp (by linarith : ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 < 2); linarith
  refine ⟨eucConfigEquiv m p, ?_, (eucConfigEquiv m).symm_apply_apply p⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq2 : ‖eucConfigEquiv m p‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
  nlinarith [norm_nonneg (eucConfigEquiv m p), mul_nonneg (Real.sqrt_nonneg 2) hRpos.le]

private lemma tendsto_radCutoff_smul {m : ℕ} (ψ : SchwartzConfig m) :
    Tendsto (fun R : ℝ => SchwartzMap.smulLeftCLM ℂ (radCutoff m R) ψ) atTop (𝓝 ψ) := by
  let χR (R : ℝ) : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (radCutoff m R) ψ
  rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨cE, hcE_pos, hcE⟩ : ∃ c > 0, ∀ p : Fin m → Momentum, ‖eucConfigEquiv m p‖ ≤ c * ‖p‖ :=
    ⟨‖(eucConfigEquiv m).toContinuousLinearMap‖ + 1, by positivity, fun p =>
      ((eucConfigEquiv m).toContinuousLinearMap.le_opNorm p).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p))⟩
  have hderiv_bd (i : ℕ) : ∃ (M : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Fin m → Momentum,
      ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff m R q) p‖ ≤ B * (1 + ‖p‖) ^ M := by
    let g₁ : (Fin m → Momentum) → ℂ := fun q => (1 : ℂ) - radCutoff m 1 q
    have hg₁_temp : Function.HasTemperateGrowth g₁ :=
      (Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_radCutoff m 1)
    obtain ⟨M, C, hC⟩ := hg₁_temp.2 i
    refine ⟨M, max C 0, le_max_right _ _, fun R hR p => ?_⟩
    have hRpos : 0 < R := by linarith
    let S_R : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := R⁻¹ • ContinuousLinearMap.id ℝ _
    have hcomp_eq : (fun q => (1 : ℂ) - radCutoff m R q) = g₁ ∘ ⇑S_R := funext fun q => by
      simp only [Function.comp_apply, g₁, radCutoff, S_R, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
      congr 2; field_simp [hRpos.ne']
    rw [hcomp_eq, S_R.iteratedFDeriv_comp_right (n := (i : ℕ∞))
      (hg₁_temp.1.of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hS_norm : ‖S_R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      change ‖R⁻¹ • q‖ ≤ 1 * ‖q‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg q) (inv_le_one_of_one_le₀ hR)
    have hSp_norm : ‖S_R p‖ ≤ ‖p‖ := (S_R.le_opNorm p).trans (mul_le_of_le_one_left (norm_nonneg p) hS_norm)
    have hpow_le : (1 + ‖S_R p‖) ^ M ≤ (1 + ‖p‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
    have hnorm_p : ‖iteratedFDeriv ℝ i g₁ (S_R p)‖ ≤ max C 0 * (1 + ‖p‖) ^ M :=
      (hC (S_R p)).trans (mul_le_mul (le_max_left C 0) hpow_le (by positivity) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hS_norm) (norm_nonneg _)).trans
      (by simpa using hnorm_p)
  choose M B hB_nn hB using hderiv_bd
  let C_tot : ℝ := cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
    ((2 : ℝ) ^ M i * (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ + SchwartzMap.seminorm ℂ (k + 1 + M i) (n - i) ψ))
  have hC_nn : 0 ≤ C_tot := mul_nonneg hcE_pos.le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (mul_nonneg (by positivity)
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))
  refine Filter.eventually_atTop.mpr ⟨max 1 (C_tot / ε + 1), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_gt : C_tot / ε < R := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hR)
  have hsem : SchwartzMap.seminorm ℂ k n (χR R - ψ) ≤ C_tot / R := by
    rw [← map_neg_eq_map, neg_sub]
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (div_nonneg hC_nn hR_pos.le) fun p => ?_
    have hfn : (⇑(ψ - χR R) : (Fin m → Momentum) → ℂ) = fun q => ((1 : ℂ) - radCutoff m R q) * ψ q :=
      funext fun q => by
        change ψ q - SchwartzMap.smulLeftCLM ℂ (radCutoff m R) ψ q = _
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff m R), smul_eq_mul]; ring
    by_cases hsmall : ‖eucConfigEquiv m p‖ < R
    · have hopen : IsOpen { q : Fin m → Momentum | ‖eucConfigEquiv m q‖ < R } :=
        isOpen_lt (continuous_norm.comp (eucConfigEquiv m).continuous) continuous_const
      have hev : (⇑(ψ - χR R) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun q hq => by
          change (⇑(ψ - χR R)) q = 0; rw [hfn]
          have hsq : ‖eucConfigEquiv m q‖ ^ 2 < R ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (eucConfigEquiv m q)]) hq
          have hge1 : 1 ≤ 2 - ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 := by
            have : ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (pow_pos hR_pos 2)).mpr hsq; linarith
          simp [radCutoff, Real.smoothTransition.one_of_one_le hge1]
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact div_nonneg hC_nn hR_pos.le
    · push Not at hsmall
      have hmul_le : R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) ≤ C_tot := by
        have hleib : ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖ ≤
            ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff m R q) p‖ *
              ‖iteratedFDeriv ℝ (n - i) ψ p‖ := by
          rw [hfn]
          exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
            ((Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_radCutoff m R)).1
            (ψ.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
        have h1p (d' : ℕ) : (1 + ‖p‖) ^ d' ≤ (2 : ℝ) ^ d' * (1 + ‖p‖ ^ d') := by
          rcases le_total 1 ‖p‖ with h | h
          · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2 * ‖p‖) d').trans_eq (mul_pow 2 _ d')
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) d']
          · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2) d'
            nlinarith [pow_nonneg (norm_nonneg p) d', pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) d']
        calc R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖)
            ≤ (cE * ‖p‖) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hcE p]) (mul_nonneg (pow_nonneg (norm_nonneg p) k) (norm_nonneg _))
          _ = cE * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) := by rw [pow_succ]; ring
          _ ≤ cE * (‖p‖ ^ (k + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff m R q) p‖ * ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) _)) hcE_pos.le
          _ = cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff m R q) p‖ *
                (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ C_tot := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hcE_pos.le
              have hBi := (hB i R hR1 p).trans (mul_le_mul_of_nonneg_left (h1p (M i)) (hB_nn i))
              calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff m R q) p‖ *
                    (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)
                  ≤ (n.choose i : ℝ) * (B i * ((2 : ℝ) ^ M i * (1 + ‖p‖ ^ M i))) *
                      (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBi (Nat.cast_nonneg _)) (by positivity)
                _ = (n.choose i : ℝ) * B i * ((2 : ℝ) ^ M i *
                      (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖ +
                       ‖p‖ ^ (k + 1 + M i) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)) := by rw [pow_add]; ring
                _ ≤ (n.choose i : ℝ) * B i * ((2 : ℝ) ^ M i *
                      (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ +
                       SchwartzMap.seminorm ℂ (k + 1 + M i) (n - i) ψ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (add_le_add (SchwartzMap.le_seminorm ℂ (k + 1) (n - i) ψ p)
                        (SchwartzMap.le_seminorm ℂ (k + 1 + M i) (n - i) ψ p)) (by positivity))
                      (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
      exact (le_div_iff₀' hR_pos).mpr hmul_le
  exact hsem.trans_lt ((div_lt_iff₀ hR_pos).mpr (by have := (div_lt_iff₀ hε).mp hR_gt; linarith))

/-! ### Section 3: Unconditional SNAG Forward-Cone Support for Tempered `(m+1)`-Point Vacuum Distributions -/

/-- **Unconditional SNAG Forward-Cone Fourier Support for Tempered `(m+1)`-Point Vacuum Distributions:**
For ANY pure 4D Wightman field theory `F : PureWightmanField4D ρ H`, ANY `m : ℕ`, ANY spinor
multi-index `α : Fin (m + 1) → Fin d`, and ANY tempered distribution `W_diff : SchwartzConfig m →L[ℂ] ℂ`
representing the `(m + 1)`-point vacuum expectation value on `diffConvSchwartz f`, `W_diff`
automatically satisfies `HasForwardConeFourierSupport m W_diff` directly from the SNAG momentum PVM. -/
theorem snag_diffDist_fourierSupport {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℕ} (α : Fin (m + 1) → Fin d)
    (W_diff : SchwartzConfig m →L[ℂ] ℂ)
    (hrep : ∀ f : Fin (m + 1) → TestFn4D,
      ⟪F.Ω, (evalPureStarWord F (List.ofFn fun k => (false, α k, f k)) : H)⟫_ℂ =
        W_diff (diffConvSchwartz f)) :
    HasForwardConeFourierSupport m W_diff := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := W_diff.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  let g₀ : SchwartzConfig m := diffConvSchwartz fun _ : Fin (m + 1) => gaussChi0
  let A₀ : SchwartzConfig m := nPointMinkFourierPosCLE m g₀
  have hA₀_ne : ∀ p, A₀ p ≠ 0 := nPointMinkFourierPosCLE_diffConvSchwartz_gaussChi0_ne_zero
  have hmod_eq (ξ : Fin m → Momentum) :
      T_hat (modulateSchwartz A₀ ξ) =
        ⟪F.Ω, (shiftedGapWordVec F (fun _ => false) α (fun _ => gaussChi0) (Fin.cons 0 ξ) : H)⟫_ℂ := by
    let a : Fin (m + 1) → Momentum := Fin.cases 0 (prefixSumConfig ξ)
    have hdiff : (fun j : Fin m => a j.succ - a j.castSucc) = ξ := by
      funext j
      by_cases hj : j.1 = 0
      · have hcast0 : j.castSucc = 0 := Fin.ext hj
        rw [hcast0]; simp only [a, Fin.cases_succ, Fin.cases_zero, sub_zero, prefixSumConfig]
        simp_rw [show ∀ i : Fin m, (if i.1 ≤ j.1 then ξ i else 0) = if i = j then ξ i else 0 from fun i => by
          by_cases hi : i = j
          · subst hi; simp
          · have : i.1 ≠ 0 := fun h0 => hi (Fin.ext (by omega))
            simp [hi, hj, show ¬ i.1 ≤ 0 by omega]]
        simp
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
        let j' : Fin m := ⟨j.1 - 1, by omega⟩
        have hcast : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
        rw [hcast]; simp only [a, Fin.cases_succ, prefixSumConfig]
        rw [← Finset.sum_sub_distrib]
        simp_rw [show ∀ i : Fin m, (if i.1 ≤ j.1 then ξ i else 0) - (if i.1 ≤ j'.1 then ξ i else 0) =
            if i = j then ξ i else 0 from fun i => by
          by_cases hi : i = j
          · subst hi; simp [j', show ¬ i.1 ≤ i.1 - 1 by omega]
          · have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
            by_cases hle : i.1 ≤ j.1
            · simp [hi, hle, j', show i.1 ≤ j.1 - 1 by omega]
            · simp [hi, hle, j', show ¬ i.1 ≤ j.1 - 1 by omega]]
        simp
    have hgap : shiftGapConfig a = Fin.cons 0 ξ := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [shiftGapConfig, a]
      · unfold shiftGapConfig
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Fin.cons_succ]
        have hprev : (⟨j.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
        rw [hprev]; exact congr_fun hdiff j
    have htr := nPointMinkFourierPosCLE_diffConvSchwartz_trans (fun _ : Fin (m + 1) => gaussChi0) a
    rw [hdiff] at htr
    change W_diff ((nPointMinkFourierPosCLE m).symm (modulateSchwartz A₀ ξ)) = _
    rw [← htr, ContinuousLinearEquiv.symm_apply_apply, ← hrep,
      evalPureStarWord_trans_eq_shiftedGapWordVec, hgap]
  refine hasForwardConeFourierSupport_of_coordConeVanishing ?_
  intro k η hη
  have hcomp_zero (ηc : SchwartzConfig m)
      (hηc_comp : HasCompactSupport (ηc : (Fin m → Momentum) → ℂ))
      (hηc_van : ∀ p : Fin m → Momentum, p k ∈ Spacetime.WightmanTube.ClosedForwardCone → ηc p = 0) :
      T_hat ηc = 0 := by
    let ψ : SchwartzConfig m := divCompactSchwartz ηc A₀ hηc_comp hA₀_ne
    have hψ_mul : SchwartzMap.smulLeftCLM ℂ ψ A₀ = ηc := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
      change (ηc p / A₀ p) * A₀ p = ηc p
      exact div_mul_cancel₀ _ (hA₀_ne p)
    have hψ_van : ∀ p : Fin m → Momentum, p k ∈ Spacetime.WightmanTube.ClosedForwardCone → ψ p = 0 := by
      intro p hp; change ηc p / A₀ p = 0; rw [hηc_van p hp, zero_div]
    rw [← hψ_mul]
    set φ : SchwartzConfig m := (nPointMinkFourierPosCLE m).symm ψ
    have hfourier_eq : nPointMinkFourierPosCLE m φ = ψ := ContinuousLinearEquiv.apply_symm_apply _ ψ
    rw [← hfourier_eq, ← integral_schwartz_mul_apply_modulateSchwartz T_hat A₀ φ]
    cases m with
    | zero => exact Fin.elim0 k
    | succ m' =>
      obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin (m' + 1) → Momentum) ℂ)
        ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
      have hT_sum (χ : SchwartzConfig (m' + 1)) :
          ‖T_hat χ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 χ := by
        refine (hT_bd χ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
        clear hT_bd; induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      let N_max : ℕ := s.sup Prod.snd
      have hT_poly : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Fin (m' + 1) → Momentum,
          ‖T_hat (modulateSchwartz A₀ ξ)‖ ≤ B * (1 + ‖ξ‖) ^ N_max := by
        choose Bkn hBkn_nn hBkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le A₀ kn.1 kn.2
        refine ⟨(C_T : ℝ) * ∑ kn ∈ s, Bkn kn, mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn),
          fun ξ => (hT_sum _).trans ?_⟩
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn hkn => (hBkn kn ξ).trans ?_) C_T.coe_nonneg
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg ξ])
          (Finset.le_sup (f := Prod.snd) hkn)) (hBkn_nn kn)
      rcases hT_poly with ⟨B, hB_nn, hB_bd⟩
      have hF_int : Integrable (fun ξ : Fin (m' + 1) → Momentum => φ ξ * T_hat (modulateSchwartz A₀ ξ)) volume := by
        have h1 : Integrable (fun ξ : Fin (m' + 1) → Momentum =>
            (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖)) volume :=
          ((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ N_max)).const_mul _
        refine h1.mono' (φ.continuous.mul (continuous_apply_modulateSchwartz T_hat A₀)).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [norm_mul]
        have h2 : (1 + ‖ξ‖) ^ N_max ≤ (2 : ℝ) ^ N_max * (1 + ‖ξ‖ ^ N_max) := by
          rcases le_total 1 ‖ξ‖ with h | h
          · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖) N_max).trans_eq (mul_pow 2 _ _)
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_max]
          · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2) N_max
            nlinarith [pow_nonneg (norm_nonneg ξ) N_max, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_max]
        calc ‖φ ξ‖ * ‖T_hat (modulateSchwartz A₀ ξ)‖
            ≤ ‖φ ξ‖ * (B * (1 + ‖ξ‖) ^ N_max) := mul_le_mul_of_nonneg_left (hB_bd ξ) (norm_nonneg _)
          _ ≤ ‖φ ξ‖ * (B * ((2 : ℝ) ^ N_max * (1 + ‖ξ‖ ^ N_max))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB_nn) (norm_nonneg _)
          _ = (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖) := by ring
      let e : (Fin (m' + 1) → Momentum) ≃ᵐ Momentum × (Fin m' → Momentum) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) k
      have hmp : MeasurePreserving e.symm
          ((volume : Measure Momentum).prod (volume : Measure (Fin m' → Momentum)))
          (volume : Measure (Fin (m' + 1) → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => (volume : Measure Momentum)) k).symm
      have hprod_int : Integrable (fun z : Momentum × (Fin m' → Momentum) =>
          φ (e.symm z) * T_hat (modulateSchwartz A₀ (e.symm z))) (volume.prod volume) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
      rw [← hmp.integral_comp' (g := fun ξ => φ ξ * T_hat (modulateSchwartz A₀ ξ)),
        MeasureTheory.integral_prod_symm _ hprod_int]
      refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
      let x₀ : Fin (m' + 1) → Momentum := e.symm (0, r)
      have hupd (u : Momentum) : e.symm (u, r) = Function.update x₀ k u := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [e, x₀, Function.update_self]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [e, x₀, hi]
      let h_slice : TestFn4D := sliceSchwartz k x₀ φ
      have hvan_slice : ∀ q ∈ Spacetime.WightmanTube.ClosedForwardCone, minkFourierPos h_slice q = 0 :=
        fun q hq => minkFourierPos_slice_nPointMinkFourierInv_eq_zero k ψ x₀ q (fun p hp => hψ_van p (hp ▸ hq))
      obtain ⟨Φ, χ, hΦχ⟩ := shiftedGapWordVec_split F k.succ (fun _ => false) α (fun _ => gaussChi0)
        (Fin.cons 0 x₀) ⟨F.Ω, F.Ω_mem_domain⟩
      have hcons_upd (u : Momentum) :
          (Fin.cons (α := fun _ => Momentum) 0 (Function.update x₀ k u) : Fin (m' + 2) → Momentum) =
            Function.update (Fin.cons (α := fun _ => Momentum) 0 x₀ : Fin (m' + 2) → Momentum) k.succ u := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · by_cases hj : j = k
          · subst hj; simp
          · simp [hj, (Fin.succ_injective _).ne hj]
      change ∫ u : Momentum, φ (e.symm (u, r)) * T_hat (modulateSchwartz A₀ (e.symm (u, r))) = 0
      simp_rw [hupd, hmod_eq, hcons_upd, hΦχ]
      exact snag_integral_inner_eq_zero F.U F.U_trans_cont F.spectral_condition (Φ : H) (χ : H) hvan_slice
  have htend_val : Tendsto (fun R : ℝ => T_hat (SchwartzMap.smulLeftCLM ℂ (radCutoff m R) η)) atTop (𝓝 (T_hat η)) :=
    (T_hat.continuous.tendsto η).comp (tendsto_radCutoff_smul η)
  have hzero_R : ∀ R : ℝ, 1 ≤ R → T_hat (SchwartzMap.smulLeftCLM ℂ (radCutoff m R) η) = 0 := fun R hR =>
    hcomp_zero _ (hasCompactSupport_radCutoff_smul R hR η) fun p hp => by
      change SchwartzMap.smulLeftCLM ℂ (radCutoff m R) η p = 0
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff m R), hη p hp, smul_zero]
  exact tendsto_nhds_unique htend_val
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => (hzero_R R hR).symm⟩))

end
end SymmetryPhysics.Spacetime.Wightman
