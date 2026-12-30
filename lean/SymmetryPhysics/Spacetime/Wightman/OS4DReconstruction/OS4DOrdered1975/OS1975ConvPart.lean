/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975S0Factorization

/-!
# 4D Single-Variable Translation-Partition Identity

Proves `integral_testFn4D_mul_trans`: for any tempered functional `T : TestFn4D →L[ℂ] ℂ`
and any `χ F₀ : TestFn4D`,
```
∫ u : Momentum, T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)
  = (∫ u : Momentum, χ u) * T F₀.
```
This is the 4D partition-of-unity identity used to factorize translation-invariant
distributions defined only on `S0Config (m + 1)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal

noncomputable section

private def lift1Equiv : (Fin 1 → Momentum) ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x 0, invFun := fun u _ => u
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun x => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }

private def lift1CLE : TestFn4D ≃L[ℂ] SchwartzConfig 1 := schwartzCompCLE lift1Equiv

private lemma modulate_lift1_eq (g : TestFn4D) (a : Fin 1 → Momentum) :
    modulateSchwartz (nPointMinkFourierPosCLE 1 (lift1CLE g)) a =
      nPointMinkFourierPosCLE 1 (lift1CLE (euclidTransTestFn (a 0) g)) := by
  ext p
  rw [modulateSchwartz_apply, nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
  have h1 (h : TestFn4D) : nPointMinkFourierPos 1 (lift1CLE h) p = minkFourierPos h (p 0) := by
    have hprod : lift1CLE h = prodSchwartz (fun _ : Fin 1 => h) := by
      ext x; change h (x 0) = ∏ _k : Fin 1, h (x 0); simp
    rw [hprod, nPointMinkFourierPos_prodSchwartz]; simp
  rw [h1 g, h1 (euclidTransTestFn (a 0) g)]
  unfold minkFourierPos
  simp_rw [euclidTransTestFn_apply]
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun x => g (x - a 0) * Complex.exp (I * (minkDot (p 0) x : ℂ))) (a 0), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only; rw [add_sub_cancel_right]
  have hexp : Complex.exp (phaseCLM (ofRealConfig a) p) * Complex.exp (I * (minkDot (p 0) u : ℂ)) =
      Complex.exp (I * (minkDot (p 0) (u + a 0) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp [phaseCLM_apply, minkowskiBilinC, minkDot, ofRealConfig, ofRealVec]; ring
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexp]

/-- Convolution `conv4D f g` on `TestFn4D` via 1-point Fourier multiplication. -/
private def conv4D (f g : TestFn4D) : TestFn4D :=
  lift1CLE.symm ((nPointMinkFourierPosCLE 1).symm
    (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 (lift1CLE f)) (nPointMinkFourierPosCLE 1 (lift1CLE g))))

private lemma conv4D_comm (f g : TestFn4D) : conv4D f g = conv4D g f := by
  unfold conv4D; congr 2; ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 1 (lift1CLE f)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 1 (lift1CLE g)).hasTemperateGrowth,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma eval_conv4D_eq_integral (T : TestFn4D →L[ℂ] ℂ) (f g : TestFn4D) :
    (∫ u : Momentum, f u * T (euclidTransTestFn u g)) = T (conv4D f g) := by
  let T_hat : SchwartzConfig 1 →L[ℂ] ℂ :=
    (T.comp lift1CLE.symm.toContinuousLinearMap).comp (nPointMinkFourierPosCLE 1).symm.toContinuousLinearMap
  have h1 := integral_schwartz_mul_apply_modulateSchwartz T_hat
    (nPointMinkFourierPosCLE 1 (lift1CLE g)) (lift1CLE f)
  have hmod (a : Fin 1 → Momentum) :
      T_hat (modulateSchwartz (nPointMinkFourierPosCLE 1 (lift1CLE g)) a) = T (euclidTransTestFn (a 0) g) := by
    rw [modulate_lift1_eq]
    change T (lift1CLE.symm ((nPointMinkFourierPosCLE 1).symm (nPointMinkFourierPosCLE 1 (lift1CLE _)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp_rw [hmod] at h1
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Momentum)
      (volume : Measure (Fin 1 → Momentum)) (volume : Measure Momentum) :=
    volume_preserving_funUnique (Fin 1) Momentum
  have hLHS : (∫ a : Fin 1 → Momentum, lift1CLE f a * T (euclidTransTestFn (a 0) g)) =
      ∫ u : Momentum, f u * T (euclidTransTestFn u g) :=
    hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Momentum).measurableEmbedding
      (fun u => f u * T (euclidTransTestFn u g))
  rw [← hLHS, h1]; rfl

/-- Scaled 4D Gaussian `gaussScale R x = gaussChi0 (R⁻¹ • x)` for `0 < R`. -/
private def gaussScale (R : ℝ) (hR : 0 < R) : TestFn4D :=
  schwartzCompCLE (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : Momentum => R⁻¹ • x
      invFun := fun x : Momentum => R • x
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun _ _ => smul_comm _ _ _
      left_inv := fun x => by simp [smul_smul, hR.ne']
      right_inv := fun x => by simp [smul_smul, hR.ne'] }) gaussChi0

private lemma gaussScale_apply {R : ℝ} (hR : 0 < R) (x : Momentum) :
    gaussScale R hR x = ((Real.exp (-eucNormSq x / (2 * R ^ 2)) : ℝ) : ℂ) := by
  change ((Real.exp (-eucNormSq (R⁻¹ • x) / 2) : ℝ) : ℂ) = _
  congr 2
  have heuc : eucNormSq (R⁻¹ • x) = (R⁻¹) ^ 2 * eucNormSq x := by
    simp only [eucNormSq, Pi.smul_apply, smul_eq_mul]; ring
  rw [heuc]; field_simp [hR.ne']

private lemma norm_iteratedFDeriv_gaussScale_le {R : ℝ} (hR : 1 ≤ R) (l : ℕ) (x : Momentum) :
    ‖iteratedFDeriv ℝ l (⇑(gaussScale R (by linarith))) x‖ ≤
      R⁻¹ ^ l * SchwartzMap.seminorm ℂ 0 l gaussChi0 := by
  let e : Momentum →L[ℝ] Momentum := R⁻¹ • ContinuousLinearMap.id ℝ Momentum
  have hfun : (⇑(gaussScale R (by linarith)) : Momentum → ℂ) = ⇑gaussChi0 ∘ e :=
    funext fun y => rfl
  rw [hfun, e.iteratedFDeriv_comp_right (n := l) ((gaussChi0.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := l) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have he_norm : ‖e‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖R⁻¹ • v‖ ≤ R⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hprod : (∏ _ : Fin l, ‖e‖) ≤ R⁻¹ ^ l := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) he_norm l
  have hsn : ‖iteratedFDeriv ℝ l (⇑gaussChi0) (e x)‖ ≤ SchwartzMap.seminorm ℂ 0 l gaussChi0 := by
    simpa using SchwartzMap.le_seminorm ℂ 0 l gaussChi0 (e x)
  rw [mul_comm]
  exact mul_le_mul hprod hsn (norm_nonneg _) (by positivity)

private lemma norm_gaussScale_sub_one_le {R : ℝ} (hR : 1 ≤ R) (x : Momentum) :
    ‖gaussScale R (by linarith) x - 1‖ ≤ 2 * ‖x‖ ^ 2 / R ^ 2 := by
  rw [gaussScale_apply (by linarith), show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hnn : 0 ≤ eucNormSq x / (2 * R ^ 2) := div_nonneg (by
    unfold eucNormSq; positivity) (by positivity)
  have hle1 : Real.exp (-eucNormSq x / (2 * R ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith)
  have hge : 1 - eucNormSq x / (2 * R ^ 2) ≤ Real.exp (-eucNormSq x / (2 * R ^ 2)) := by
    have := Real.add_one_le_exp (-eucNormSq x / (2 * R ^ 2))
    rw [neg_div] at this ⊢; linarith
  rw [abs_of_nonpos (by linarith)]
  have heuc : eucNormSq x ≤ 4 * ‖x‖ ^ 2 := by
    unfold eucNormSq
    have hsq (i : Fin 4) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
      have hi := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at hi
      rw [← sq_abs]
      nlinarith [abs_nonneg (x i), norm_nonneg x]
    linarith [hsq 0, hsq 1, hsq 2, hsq 3]
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  calc -(Real.exp (-eucNormSq x / (2 * R ^ 2)) - 1)
      ≤ eucNormSq x / (2 * R ^ 2) := by linarith
    _ ≤ (4 * ‖x‖ ^ 2) / (2 * R ^ 2) := div_le_div_of_nonneg_right heuc (by positivity)
    _ = 2 * ‖x‖ ^ 2 / R ^ 2 := by ring

private lemma iteratedFDeriv_conv4D_eval (f g : TestFn4D) (l : ℕ) (v : Momentum)
    (w : Fin l → Momentum) :
    iteratedFDeriv ℝ l (⇑(conv4D f g)) v w =
      ∫ u : Momentum, f u * iteratedFDeriv ℝ l (⇑g) (v - u) w := by
  let ev_lin : TestFn4D →ₗ[ℂ] ℂ :=
    { toFun := fun h => iteratedFDeriv ℝ l (⇑h) v w
      map_add' := fun h₁ h₂ => by
        have hadd : (⇑(h₁ + h₂) : Momentum → ℂ) = ⇑h₁ + ⇑h₂ := rfl
        rw [hadd, iteratedFDeriv_add_apply ((h₁.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          ((h₂.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        rfl
      map_smul' := fun c h => by
        have hsm : (⇑(c • h) : Momentum → ℂ) = c • ⇑h := rfl
        rw [hsm, iteratedFDeriv_const_smul_apply ((h.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        rfl }
  have hev_cont : Continuous ev_lin := by
    have hws := schwartz_withSeminorms ℂ Momentum ℂ
    refine hws.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) ev_lin fun _ => ?_
    let C : ℝ≥0 := ⟨∏ r : Fin l, ‖w r‖, Finset.prod_nonneg fun _ _ => norm_nonneg _⟩
    refine ⟨{(0, l)}, C, Seminorm.le_def.mpr fun h => ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, NNReal.smul_def, smul_apply, smul_eq_mul]
    change ‖iteratedFDeriv ℝ l (⇑h) v w‖ ≤ (C : ℝ) * SchwartzMap.seminorm ℂ 0 l h
    calc ‖iteratedFDeriv ℝ l (⇑h) v w‖
        ≤ ‖iteratedFDeriv ℝ l (⇑h) v‖ * ∏ r : Fin l, ‖w r‖ := (iteratedFDeriv ℝ l (⇑h) v).le_opNorm w
      _ ≤ SchwartzMap.seminorm ℂ 0 l h * (C : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa using SchwartzMap.le_seminorm ℂ 0 l h v) C.coe_nonneg
      _ = (C : ℝ) * SchwartzMap.seminorm ℂ 0 l h := mul_comm _ _
  have h := eval_conv4D_eq_integral ⟨ev_lin, hev_cont⟩ f g
  change ev_lin (conv4D f g) = _
  rw [show ev_lin (conv4D f g) = (⟨ev_lin, hev_cont⟩ : TestFn4D →L[ℂ] ℂ) (conv4D f g) from rfl, ← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  congr 1
  change iteratedFDeriv ℝ l (⇑(euclidTransTestFn u g)) v w = iteratedFDeriv ℝ l (⇑g) (v - u) w
  have hfun : (⇑(euclidTransTestFn u g) : Momentum → ℂ) = fun y => g (y - u) :=
    funext fun y => euclidTransTestFn_apply u g y
  rw [hfun, iteratedFDeriv_comp_sub]

/-- Single-variable translation-partition identity on `TestFn4D`. -/
theorem integral_testFn4D_mul_trans (T : TestFn4D →L[ℂ] ℂ) (χ F₀ : TestFn4D) :
    (∫ u : Momentum, T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)) =
      (∫ u : Momentum, χ u) * T F₀ := by
  let T_F₀ : TestFn4D →L[ℂ] ℂ := T.comp (SchwartzMap.smulLeftCLM ℂ F₀)
  have hcomm_smul (h : TestFn4D) :
      SchwartzMap.smulLeftCLM ℂ h F₀ = SchwartzMap.smulLeftCLM ℂ F₀ h := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply F₀.hasTemperateGrowth, smul_eq_mul, smul_eq_mul, mul_comm]
  have hseq (n : ℕ) :
      (∫ u : Momentum, gaussScale ((n : ℝ) + 1) (by positivity) u *
          T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)) =
        T (SchwartzMap.smulLeftCLM ℂ F₀ (conv4D (gaussScale ((n : ℝ) + 1) (by positivity)) χ)) := by
    have h := eval_conv4D_eq_integral T_F₀ (gaussScale ((n : ℝ) + 1) (by positivity)) χ
    simpa only [T_F₀, ContinuousLinearMap.comp_apply, hcomm_smul] using h
  -- Integrability of `u ↦ T (smulLeftCLM (euclidTransTestFn u χ) F₀)` via seminorm decay.
  have hint : Integrable (fun u : Momentum => T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)) volume := by
    obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Momentum ℂ)
      ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
    have hsn_decay (K L : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Momentum,
        SchwartzMap.seminorm ℂ K L (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀) ≤
          B * (1 + ‖u‖)⁻¹ ^ 5 := by
      let B : ℝ := 2 ^ 5 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
        (2 ^ 5 * (SchwartzMap.seminorm ℂ 0 r χ + SchwartzMap.seminorm ℂ 5 r χ) *
            SchwartzMap.seminorm ℂ K (L - r) F₀ +
          SchwartzMap.seminorm ℂ 0 r χ *
            (2 ^ 5 * (SchwartzMap.seminorm ℂ K (L - r) F₀ + SchwartzMap.seminorm ℂ (K + 5) (L - r) F₀)))
      have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
          mul_nonneg (Nat.cast_nonneg _) (add_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (add_nonneg (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) χ)
              (apply_nonneg (SchwartzMap.seminorm ℂ 5 r) χ))) (apply_nonneg (SchwartzMap.seminorm ℂ K (L - r)) F₀))
            (mul_nonneg (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) χ) (mul_nonneg (by positivity)
              (add_nonneg (apply_nonneg (SchwartzMap.seminorm ℂ K (L - r)) F₀)
                (apply_nonneg (SchwartzMap.seminorm ℂ (K + 5) (L - r)) F₀))))))
      refine ⟨B, hB_nn, fun u => ?_⟩
      have hpos : (0 : ℝ) < (1 + ‖u‖) ^ 5 := by positivity
      rw [inv_pow, ← div_eq_mul_inv]
      refine SchwartzMap.seminorm_le_bound ℂ K L _ (div_nonneg hB_nn hpos.le) fun x => ?_
      rw [le_div_iff₀ hpos]
      have hfun : (⇑(SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀) : Momentum → ℂ) =
          fun y => (euclidTransTestFn u χ) y * F₀ y := funext fun y => by
        rw [SchwartzMap.smulLeftCLM_apply_apply (euclidTransTestFn u χ).hasTemperateGrowth, smul_eq_mul]
      rw [hfun]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := L) (N := (⊤ : ℕ∞))
        ((euclidTransTestFn u χ).smooth ⊤) (F₀.smooth ⊤) x (by exact_mod_cast le_top)
      have htri : (1 + ‖u‖) ^ 5 ≤ 2 ^ 5 * ((1 + ‖x - u‖) ^ 5 + (1 + ‖x‖) ^ 5) := by
        have h1 : 1 + ‖u‖ ≤ (1 + ‖x - u‖) + (1 + ‖x‖) := by
          have := norm_sub_le x (x - u); rw [sub_sub_cancel] at this; linarith
        have h2 : (1 + ‖x - u‖) + (1 + ‖x‖) ≤ 2 * max (1 + ‖x - u‖) (1 + ‖x‖) := by
          linarith [le_max_left (1 + ‖x - u‖) (1 + ‖x‖), le_max_right (1 + ‖x - u‖) (1 + ‖x‖)]
        calc (1 + ‖u‖) ^ 5 ≤ (2 * max (1 + ‖x - u‖) (1 + ‖x‖)) ^ 5 :=
              pow_le_pow_left₀ (by positivity) (h1.trans h2) 5
          _ = 2 ^ 5 * (max (1 + ‖x - u‖) (1 + ‖x‖)) ^ 5 := mul_pow _ _ _
          _ ≤ 2 ^ 5 * ((1 + ‖x - u‖) ^ 5 + (1 + ‖x‖) ^ 5) := mul_le_mul_of_nonneg_left (by
              rcases le_total (1 + ‖x - u‖) (1 + ‖x‖) with h | h
              · rw [max_eq_right h]; linarith [pow_nonneg (show 0 ≤ 1 + ‖x - u‖ by positivity) 5]
              · rw [max_eq_left h]; linarith [pow_nonneg (show 0 ≤ 1 + ‖x‖ by positivity) 5]) (by positivity)
      have hpow5 (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 5 ≤ 2 ^ 5 * (1 + t ^ 5) := by
        have hm : 1 + t ≤ 2 * max 1 t := by linarith [le_max_left 1 t, le_max_right 1 t]
        calc (1 + t) ^ 5 ≤ (2 * max 1 t) ^ 5 := pow_le_pow_left₀ (by positivity) hm 5
          _ = 2 ^ 5 * (max 1 t) ^ 5 := mul_pow _ _ _
          _ ≤ 2 ^ 5 * (1 + t ^ 5) := mul_le_mul_of_nonneg_left (by
              rcases le_total 1 t with h | h
              · rw [max_eq_right h]; linarith
              · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ht 5]) (by positivity)
      have hder (r : ℕ) : ‖iteratedFDeriv ℝ r (⇑(euclidTransTestFn u χ)) x‖ = ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ := by
        have hf : (⇑(euclidTransTestFn u χ) : Momentum → ℂ) = fun y => χ (y - u) :=
          funext fun y => euclidTransTestFn_apply u χ y
        rw [hf, iteratedFDeriv_comp_sub]
      calc ‖x‖ ^ K * ‖iteratedFDeriv ℝ L (fun y => (euclidTransTestFn u χ) y * F₀ y) x‖ * (1 + ‖u‖) ^ 5
          = (1 + ‖u‖) ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ L (fun y => (euclidTransTestFn u χ) y * F₀ y) x‖) := by ring
        _ ≤ (2 ^ 5 * ((1 + ‖x - u‖) ^ 5 + (1 + ‖x‖) ^ 5)) *
              (‖x‖ ^ K * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
                ‖iteratedFDeriv ℝ r (⇑(euclidTransTestFn u χ)) x‖ * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖) :=
            mul_le_mul htri (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg _) _))
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (by positivity)
        _ = 2 ^ 5 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
              (((1 + ‖x - u‖) ^ 5 * ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖) * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖) +
               ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ * ((1 + ‖x‖) ^ 5 * ‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_; rw [hder r]; ring
        _ ≤ B := by
            dsimp only [B]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)) (by positivity)
            · have h1 : (1 + ‖x - u‖) ^ 5 * ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ ≤
                  2 ^ 5 * (SchwartzMap.seminorm ℂ 0 r χ + SchwartzMap.seminorm ℂ 5 r χ) := by
                calc _ ≤ 2 ^ 5 * (1 + ‖x - u‖ ^ 5) * ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ :=
                      mul_le_mul_of_nonneg_right (hpow5 _ (norm_nonneg _)) (norm_nonneg _)
                  _ = 2 ^ 5 * (‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ + ‖x - u‖ ^ 5 * ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
                      (by simpa using SchwartzMap.le_seminorm ℂ 0 r χ (x - u))
                      (SchwartzMap.le_seminorm ℂ 5 r χ (x - u))) (by positivity)
              exact mul_le_mul h1 (SchwartzMap.le_seminorm ℂ K (L - r) F₀ x)
                (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
                (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
            · have h1 : ‖iteratedFDeriv ℝ r (⇑χ) (x - u)‖ ≤ SchwartzMap.seminorm ℂ 0 r χ := by
                simpa using SchwartzMap.le_seminorm ℂ 0 r χ (x - u)
              have h2 : (1 + ‖x‖) ^ 5 * ‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖ ≤
                  2 ^ 5 * (SchwartzMap.seminorm ℂ K (L - r) F₀ + SchwartzMap.seminorm ℂ (K + 5) (L - r) F₀) := by
                calc _ ≤ (2 ^ 5 * (1 + ‖x‖ ^ 5)) * ‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpow5 _ (norm_nonneg _))
                        (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
                  _ = 2 ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖ +
                        ‖x‖ ^ (K + 5) * ‖iteratedFDeriv ℝ (L - r) (⇑F₀) x‖) := by rw [pow_add]; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
                      (SchwartzMap.le_seminorm ℂ K (L - r) F₀ x)
                      (SchwartzMap.le_seminorm ℂ (K + 5) (L - r) F₀ x)) (by positivity)
              exact mul_le_mul h1 h2 (by positivity) (apply_nonneg _ _)
    choose B hB_nn hB using fun p : ℕ × ℕ => hsn_decay p.1 p.2
    have hcont : Continuous fun u : Momentum => T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀) := by
      have heq : (fun u : Momentum => T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)) =
          fun u => T_F₀ (euclidTransTestFn u χ) := funext fun u => by
        simp only [T_F₀, ContinuousLinearMap.comp_apply, hcomm_smul]
      rw [heq]; exact T_F₀.continuous.comp (continuous_poincareTrans_testFn χ)
    have hint5 : Integrable (fun u : Momentum => (1 + ‖u‖)⁻¹ ^ 5) volume := by
      have h1 := integrable_one_add_norm (E := Momentum) (μ := (volume : Measure Momentum)) (r := (5 : ℝ)) (by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Module.finrank_self, smul_eq_mul, mul_one]; norm_num)
      exact h1.congr (ae_of_all _ fun u => by
        dsimp only; rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_pow])
    refine (hint5.const_mul ((C_T : ℝ) * ∑ p ∈ s, B p)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have h1 : ‖T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)‖ ≤
        (C_T : ℝ) * (s.sup (schwartzSeminormFamily ℂ Momentum ℂ))
          (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀) := by
      simpa [Seminorm.le_def, NNReal.smul_def, smul_eq_mul] using Seminorm.le_def.mp hT_bd
        (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)
    have hsup (t : Finset (ℕ × ℕ)) (ψ : TestFn4D) :
        (t.sup (schwartzSeminormFamily ℂ Momentum ℂ)) ψ ≤ ∑ p ∈ t, SchwartzMap.seminorm ℂ p.1 p.2 ψ := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
        exact sup_le (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
          (le_add_of_nonneg_of_le (apply_nonneg _ _) ih)
    calc ‖T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)‖
        ≤ (C_T : ℝ) * ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀) :=
          h1.trans (mul_le_mul_of_nonneg_left (hsup s _) C_T.coe_nonneg)
      _ ≤ (C_T : ℝ) * ∑ p ∈ s, (B p * (1 + ‖u‖)⁻¹ ^ 5) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hB p u) C_T.coe_nonneg
      _ = (C_T : ℝ) * (∑ p ∈ s, B p) * (1 + ‖u‖)⁻¹ ^ 5 := by rw [← Finset.sum_mul]; ring
  -- Limit 1: LHS converges by dominated convergence.
  have hlim_L : Tendsto (fun n : ℕ =>
      ∫ u : Momentum, gaussScale ((n : ℝ) + 1) (by positivity) u *
        T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀))
      atTop (𝓝 (∫ u : Momentum, T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun u => ‖T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)‖)
      (fun n => ((gaussScale ((n : ℝ) + 1) (by positivity)).continuous.mul (by
        have heq : (fun u : Momentum => T (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u χ) F₀)) =
            fun u => T_F₀ (euclidTransTestFn u χ) := funext fun u => by
          simp only [T_F₀, ContinuousLinearMap.comp_apply, hcomm_smul]
        rw [heq]; exact T_F₀.continuous.comp (continuous_poincareTrans_testFn χ))).aestronglyMeasurable)
      hint.norm (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
    · rw [norm_mul, gaussScale_apply (by positivity), Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle1 : Real.exp (-eucNormSq u / (2 * ((n : ℝ) + 1) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (by unfold eucNormSq; positivity) (by positivity)))
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    · have hg1 : Tendsto (fun n : ℕ => gaussScale ((n : ℝ) + 1) (by positivity) u) atTop (𝓝 1) := by
        have hga (n : ℕ) : gaussScale ((n : ℝ) + 1) (by positivity) u =
            ((Real.exp (-eucNormSq u / (2 * ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := gaussScale_apply _ u
        simp_rw [hga]
        have hexp0 : Tendsto (fun n : ℕ => -eucNormSq u / (2 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
          rw [zero_pow two_ne_zero] at h1
          have h2 := h1.const_mul (-eucNormSq u / 2)
          rw [mul_zero] at h2
          exact h2.congr fun n => by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]
        have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp hexp0))
        simpa [Function.comp_def, Real.exp_zero] using hcomp
      simpa only [one_mul] using hg1.mul tendsto_const_nhds
  -- Limit 2: `smulLeftCLM F₀ (conv4D (gaussScale (n + 1)) χ) → (∫ χ) • F₀` in `TestFn4D`.
  have hlim_R_schwartz : Tendsto (fun n : ℕ =>
      SchwartzMap.smulLeftCLM ℂ F₀ (conv4D (gaussScale ((n : ℝ) + 1) (by positivity)) χ))
      atTop (𝓝 ((∫ u : Momentum, χ u) • F₀)) := by
    rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _]
    intro ⟨K, L⟩ ε hε
    let I0 : ℝ := ∫ u : Momentum, ‖χ u‖
    let I2 : ℝ := ∫ u : Momentum, ‖u‖ ^ 2 * ‖χ u‖
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => norm_nonneg _
    have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hint_u2 : Integrable (fun u : Momentum => ‖u‖ ^ 2 * ‖χ u‖) volume := by
      have hint6 : Integrable (fun u : Momentum => (1 + ‖u‖)⁻¹ ^ 6) volume := by
        have h1 := integrable_one_add_norm (E := Momentum) (μ := (volume : Measure Momentum)) (r := (6 : ℝ)) (by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Module.finrank_self, smul_eq_mul, mul_one]; norm_num)
        exact h1.congr (ae_of_all _ fun u => by
          dsimp only; rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_pow])
      refine (hint6.const_mul (2 ^ 8 * (SchwartzMap.seminorm ℂ 0 0 χ + SchwartzMap.seminorm ℂ 8 0 χ))).mono'
        ((continuous_norm.pow 2).mul χ.continuous.norm).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), inv_pow, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have h8 : ‖u‖ ^ 2 * (1 + ‖u‖) ^ 6 ≤ 2 ^ 8 * (1 + ‖u‖ ^ 8) := by
        have hm : 1 + ‖u‖ ≤ 2 * max 1 ‖u‖ := by linarith [le_max_left 1 ‖u‖, le_max_right 1 ‖u‖]
        have h1 : ‖u‖ ^ 2 * (1 + ‖u‖) ^ 6 ≤ (max 1 ‖u‖) ^ 2 * (2 * max 1 ‖u‖) ^ 6 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖u‖) 2)
            (pow_le_pow_left₀ (by positivity) hm 6) (by positivity) (by positivity)
        have h2 : (max 1 ‖u‖) ^ 2 * (2 * max 1 ‖u‖) ^ 6 = 2 ^ 6 * (max 1 ‖u‖) ^ 8 := by ring
        have h3 : (max 1 ‖u‖) ^ 8 ≤ 1 + ‖u‖ ^ 8 := by
          rcases le_total 1 ‖u‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg u) 8]
        calc ‖u‖ ^ 2 * (1 + ‖u‖) ^ 6 ≤ 2 ^ 6 * (1 + ‖u‖ ^ 8) := by linarith
          _ ≤ 2 ^ 8 * (1 + ‖u‖ ^ 8) := by nlinarith [pow_nonneg (norm_nonneg u) 8]
      calc ‖u‖ ^ 2 * ‖χ u‖ * (1 + ‖u‖) ^ 6
          = ‖u‖ ^ 2 * (1 + ‖u‖) ^ 6 * ‖χ u‖ := by ring
        _ ≤ 2 ^ 8 * (1 + ‖u‖ ^ 8) * ‖χ u‖ := mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
        _ = 2 ^ 8 * (‖χ u‖ + ‖u‖ ^ 8 * ‖χ u‖) := by ring
        _ ≤ 2 ^ 8 * (SchwartzMap.seminorm ℂ 0 0 χ + SchwartzMap.seminorm ℂ 8 0 χ) :=
            mul_le_mul_of_nonneg_left (add_le_add (by simpa using SchwartzMap.le_seminorm ℂ 0 0 χ u)
              (by simpa using SchwartzMap.le_seminorm ℂ 8 0 χ u)) (by positivity)
    let C_bd : ℝ := (4 * I0 * SchwartzMap.seminorm ℂ (K + 2) L F₀ + 4 * I2 * SchwartzMap.seminorm ℂ K L F₀) +
      ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
        (SchwartzMap.seminorm ℂ 0 r gaussChi0 * I0) * SchwartzMap.seminorm ℂ K (L - r) F₀
    have hC_nn : 0 ≤ C_bd := add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hI0_nn) (apply_nonneg _ _))
        (mul_nonneg (mul_nonneg (by positivity) hI2_nn) (apply_nonneg _ _)))
      (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (apply_nonneg _ _) hI0_nn)) (apply_nonneg _ _))
    have hbound (n : ℕ) :
        SchwartzMap.seminorm ℂ K L
          (SchwartzMap.smulLeftCLM ℂ F₀ (conv4D (gaussScale ((n : ℝ) + 1) (by positivity)) χ) -
            (∫ u : Momentum, χ u) • F₀) ≤ C_bd / ((n : ℝ) + 1) := by
      set R : ℝ := (n : ℝ) + 1
      have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hR_pos : 0 < R := by linarith
      refine SchwartzMap.seminorm_le_bound ℂ K L _ (div_nonneg hC_nn hR_pos.le) fun x => ?_
      let g_diff : Momentum → ℂ := fun y => conv4D (gaussScale R hR_pos) χ y - ∫ u : Momentum, χ u
      have hfun : (⇑(SchwartzMap.smulLeftCLM ℂ F₀ (conv4D (gaussScale R hR_pos) χ) -
            (∫ u : Momentum, χ u) • F₀) : Momentum → ℂ) = fun y => g_diff y * F₀ y := funext fun y => by
        simp only [sub_apply, SchwartzMap.smulLeftCLM_apply_apply F₀.hasTemperateGrowth, smul_apply,
          smul_eq_mul, g_diff]; ring
      rw [hfun]
      have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_diff := ((conv4D (gaussScale R hR_pos) χ).smooth ⊤).sub contDiff_const
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := L) (N := (⊤ : ℕ∞))
        hg_cd (F₀.smooth ⊤) x (by exact_mod_cast le_top)
      have hder0 : ‖iteratedFDeriv ℝ 0 g_diff x‖ ≤ (4 * ‖x‖ ^ 2 * I0 + 4 * I2) / R := by
        rw [norm_iteratedFDeriv_zero]
        have hconv0 : conv4D (gaussScale R hR_pos) χ x = ∫ u : Momentum, χ u * gaussScale R hR_pos (x - u) := by
          rw [conv4D_comm]
          have h := iteratedFDeriv_conv4D_eval χ (gaussScale R hR_pos) 0 x Fin.elim0
          simpa only [iteratedFDeriv_zero_apply] using h
        have hsub : g_diff x = ∫ u : Momentum, χ u * (gaussScale R hR_pos (x - u) - 1) := by
          dsimp only [g_diff]; rw [hconv0]
          have hint1 : Integrable (fun u : Momentum => χ u * gaussScale R hR_pos (x - u)) volume := by
            refine χ.integrable.norm.mono' (χ.continuous.mul ((gaussScale R hR_pos).continuous.comp
              (continuous_const.sub continuous_id))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
            rw [norm_mul, gaussScale_apply hR_pos, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (by unfold eucNormSq; positivity) (by positivity))))
          rw [← integral_sub hint1 χ.integrable]
          exact integral_congr_ae (ae_of_all _ fun u => by ring)
        rw [hsub]
        have hpt (u : Momentum) : ‖χ u * (gaussScale R hR_pos (x - u) - 1)‖ ≤
            (4 * ‖x‖ ^ 2 * ‖χ u‖ + 4 * (‖u‖ ^ 2 * ‖χ u‖)) / R := by
          rw [norm_mul]
          have hsub_bd := norm_gaussScale_sub_one_le hR1 (x - u)
          have hsq : ‖x - u‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
            have h1 : ‖x - u‖ ≤ ‖x‖ + ‖u‖ := norm_sub_le x u
            nlinarith [sq_nonneg (‖x‖ - ‖u‖), norm_nonneg x, norm_nonneg u, norm_nonneg (x - u)]
          have hR_le : R ≤ R ^ 2 := by nlinarith
          calc ‖χ u‖ * ‖gaussScale R hR_pos (x - u) - 1‖
              ≤ ‖χ u‖ * (2 * ‖x - u‖ ^ 2 / R ^ 2) := mul_le_mul_of_nonneg_left hsub_bd (norm_nonneg _)
            _ ≤ ‖χ u‖ * (4 * (‖x‖ ^ 2 + ‖u‖ ^ 2) / R ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
            _ ≤ ‖χ u‖ * (4 * (‖x‖ ^ 2 + ‖u‖ ^ 2) / R) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hR_pos hR_le) (norm_nonneg _)
            _ = (4 * ‖x‖ ^ 2 * ‖χ u‖ + 4 * (‖u‖ ^ 2 * ‖χ u‖)) / R := by ring
        have hint_rhs : Integrable (fun u : Momentum => (4 * ‖x‖ ^ 2 * ‖χ u‖ + 4 * (‖u‖ ^ 2 * ‖χ u‖)) / R) volume :=
          ((χ.integrable.norm.const_mul _).add (hint_u2.const_mul _)).div_const R
        calc ‖∫ u : Momentum, χ u * (gaussScale R hR_pos (x - u) - 1)‖
            ≤ ∫ u : Momentum, ‖χ u * (gaussScale R hR_pos (x - u) - 1)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u : Momentum, (4 * ‖x‖ ^ 2 * ‖χ u‖ + 4 * (‖u‖ ^ 2 * ‖χ u‖)) / R := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_rhs (ae_of_all _ hpt)
          _ = (4 * ‖x‖ ^ 2 * I0 + 4 * I2) / R := by
              rw [integral_div, integral_add (χ.integrable.norm.const_mul _) (hint_u2.const_mul _),
                integral_const_mul, integral_const_mul]
      have hder_succ (r : ℕ) (hr : 1 ≤ r) :
          ‖iteratedFDeriv ℝ r g_diff x‖ ≤ (SchwartzMap.seminorm ℂ 0 r gaussChi0 * I0) / R := by
        have hsub_der : iteratedFDeriv ℝ r g_diff x = iteratedFDeriv ℝ r (⇑(conv4D (gaussScale R hR_pos) χ)) x := by
          rw [show g_diff = ⇑(conv4D (gaussScale R hR_pos) χ) - fun _ => ∫ u : Momentum, χ u from rfl,
            iteratedFDeriv_sub_apply (((conv4D (gaussScale R hR_pos) χ).smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
        rw [hsub_der, conv4D_comm]
        refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg (mul_nonneg (apply_nonneg _ _) hI0_nn) hR_pos.le) fun w => ?_
        rw [iteratedFDeriv_conv4D_eval χ (gaussScale R hR_pos) r x w]
        have hpt (u : Momentum) : ‖χ u * iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u) w‖ ≤
            ((SchwartzMap.seminorm ℂ 0 r gaussChi0 * (∏ i : Fin r, ‖w i‖)) / R) * ‖χ u‖ := by
          rw [norm_mul]
          have h1 := (iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u)).le_opNorm w
          have h2 := norm_iteratedFDeriv_gaussScale_le hR1 r (x - u)
          have hpow_le : R⁻¹ ^ r ≤ R⁻¹ := by
            have hinv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
            calc R⁻¹ ^ r ≤ R⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) hinv1 hr
              _ = R⁻¹ := pow_one _
          have h3 : ‖iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u)‖ ≤
              SchwartzMap.seminorm ℂ 0 r gaussChi0 / R := by
            rw [div_eq_mul_inv, mul_comm]; exact h2.trans (mul_le_mul_of_nonneg_right hpow_le (apply_nonneg _ _))
          calc ‖χ u‖ * ‖iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u) w‖
              ≤ ‖χ u‖ * ((SchwartzMap.seminorm ℂ 0 r gaussChi0 / R) * ∏ i : Fin r, ‖w i‖) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
                  (norm_nonneg _)
            _ = ((SchwartzMap.seminorm ℂ 0 r gaussChi0 * (∏ i : Fin r, ‖w i‖)) / R) * ‖χ u‖ := by ring
        calc ‖∫ u : Momentum, χ u * iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u) w‖
            ≤ ∫ u : Momentum, ‖χ u * iteratedFDeriv ℝ r (⇑(gaussScale R hR_pos)) (x - u) w‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u : Momentum, ((SchwartzMap.seminorm ℂ 0 r gaussChi0 * (∏ i : Fin r, ‖w i‖)) / R) * ‖χ u‖ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (χ.integrable.norm.const_mul _) (ae_of_all _ hpt)
          _ = (SchwartzMap.seminorm ℂ 0 r gaussChi0 * I0) / R * ∏ i : Fin r, ‖w i‖ := by
              rw [integral_const_mul]; ring
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg _) _)).trans ?_
      rw [Finset.mul_sum, Finset.sum_range_succ']
      have hterm0 : ‖x‖ ^ K * ((L.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 g_diff x‖ * ‖iteratedFDeriv ℝ (L - 0) (⇑F₀) x‖) ≤
          (4 * I0 * SchwartzMap.seminorm ℂ (K + 2) L F₀ + 4 * I2 * SchwartzMap.seminorm ℂ K L F₀) / R := by
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        calc ‖x‖ ^ K * (‖iteratedFDeriv ℝ 0 g_diff x‖ * ‖iteratedFDeriv ℝ L (⇑F₀) x‖)
            ≤ ‖x‖ ^ K * (((4 * ‖x‖ ^ 2 * I0 + 4 * I2) / R) * ‖iteratedFDeriv ℝ L (⇑F₀) x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hder0 (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _)
          _ = (4 * I0 * (‖x‖ ^ (K + 2) * ‖iteratedFDeriv ℝ L (⇑F₀) x‖) +
                4 * I2 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ L (⇑F₀) x‖)) / R := by rw [pow_add]; ring
          _ ≤ (4 * I0 * SchwartzMap.seminorm ℂ (K + 2) L F₀ + 4 * I2 * SchwartzMap.seminorm ℂ K L F₀) / R :=
              div_le_div_of_nonneg_right (add_le_add
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 2) L F₀ x) (by positivity))
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K L F₀ x) (by positivity))) hR_pos.le
      have hrest : ∑ r ∈ Finset.range L,
            ‖x‖ ^ K * ((L.choose (r + 1) : ℝ) * ‖iteratedFDeriv ℝ (r + 1) g_diff x‖ *
              ‖iteratedFDeriv ℝ (L - (r + 1)) (⇑F₀) x‖) ≤
          (∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
            (SchwartzMap.seminorm ℂ 0 r gaussChi0 * I0) * SchwartzMap.seminorm ℂ K (L - r) F₀) / R := by
        rw [Finset.sum_range_succ']
        have hnn0 : 0 ≤ (L.choose 0 : ℝ) * (SchwartzMap.seminorm ℂ 0 0 gaussChi0 * I0) *
            SchwartzMap.seminorm ℂ K (L - 0) F₀ := by
          have := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) gaussChi0
          have := apply_nonneg (SchwartzMap.seminorm ℂ K (L - 0)) F₀
          positivity
        rw [add_div]
        refine le_add_of_le_of_nonneg ?_ (div_nonneg hnn0 hR_pos.le)
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun r _ => ?_
        calc ‖x‖ ^ K * ((L.choose (r + 1) : ℝ) * ‖iteratedFDeriv ℝ (r + 1) g_diff x‖ *
              ‖iteratedFDeriv ℝ (L - (r + 1)) (⇑F₀) x‖)
            = (L.choose (r + 1) : ℝ) * ‖iteratedFDeriv ℝ (r + 1) g_diff x‖ *
                (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - (r + 1)) (⇑F₀) x‖) := by ring
          _ ≤ (L.choose (r + 1) : ℝ) * ((SchwartzMap.seminorm ℂ 0 (r + 1) gaussChi0 * I0) / R) *
                SchwartzMap.seminorm ℂ K (L - (r + 1)) F₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hder_succ (r + 1) (Nat.succ_le_succ (Nat.zero_le r)))
                (Nat.cast_nonneg _)) (SchwartzMap.le_seminorm ℂ K (L - (r + 1)) F₀ x)
                (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (apply_nonneg _ _) hI0_nn) hR_pos.le))
          _ = (L.choose (r + 1) : ℝ) * (SchwartzMap.seminorm ℂ 0 (r + 1) gaussChi0 * I0) *
                SchwartzMap.seminorm ℂ K (L - (r + 1)) F₀ / R := by ring
      rw [add_comm]
      calc _ ≤ (4 * I0 * SchwartzMap.seminorm ℂ (K + 2) L F₀ + 4 * I2 * SchwartzMap.seminorm ℂ K L F₀) / R +
            (∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
              (SchwartzMap.seminorm ℂ 0 r gaussChi0 * I0) * SchwartzMap.seminorm ℂ K (L - r) F₀) / R :=
            add_le_add hterm0 hrest
        _ = C_bd / R := by dsimp only [C_bd]; ring
    have hdiv0 : Tendsto (fun n : ℕ => C_bd / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C_bd
      rw [mul_zero] at h1
      exact h1.congr fun n => by ring
    filter_upwards [Metric.tendsto_nhds.mp hdiv0 ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nn (by positivity))] at hn
    exact lt_of_le_of_lt (hbound n) hn
  have hlim_R := (T.continuous.tendsto _).comp hlim_R_schwartz
  rw [map_smul, smul_eq_mul] at hlim_R
  exact tendsto_nhds_unique hlim_L (hlim_R.congr fun n => (hseq n).symm)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
