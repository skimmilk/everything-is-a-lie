/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975MulDecay
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975TubeBridge

/-!
# Translation-Invariant Factorization on `𝒮₀(ℝ^{4(m+1)})`

Proves the exact translation-invariant factorization theorem for any translation-invariant
continuous linear functional `W : S0Config (m + 1) →L[ℂ] ℂ`:

1. `translation_invariant_diffLift_S0`: for every `F₀ : TestFn4D` and `G : S0DiffConfig m`,
   `W (diffLiftS0CLM m F₀ G) = (∫ u : Momentum, F₀ u) * W (diffLiftS0CLM m unitGauss4D G)`.
2. `translation_invariant_diffMarginal_S0`: for every `Φ : S0Config (m + 1)` with
   `hM : diffMarginal m Φ.1 ∈ ZeroAtDiffCoincidences m`,
   `W Φ = W (diffLiftS0CLM m unitGauss4D ⟨diffMarginal m Φ.1, hM⟩)`.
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

/-- Linear equivalence `(Fin (m + 1) → Momentum) ≃L[ℝ] (Fin (m + 1) → Momentum)` encoding
`(x 0, x 1 - x 0, …, x m - x (m-1))` in `Fin (m + 1)`. -/
private def diffCoordFinEquiv (m : ℕ) : (Fin (m + 1) → Momentum) ≃L[ℝ] (Fin (m + 1) → Momentum) :=
  (diffCoordEquiv m).trans
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun y => (y 0, fun j => y j.succ)
        map_add' := fun p q => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun c p => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        left_inv := fun p => by cases p; rfl
        right_inv := fun y => by funext i; refine Fin.cases rfl (fun _ => rfl) i })

private lemma schwartzCompCLE_diffCoordFinEquiv_prodSchwartz {m : ℕ}
    (f : Fin (m + 1) → TestFn4D) :
    schwartzCompCLE (diffCoordFinEquiv m) (prodSchwartz f) =
      diffLift m (f 0) (prodSchwartz (fun j : Fin m => f j.succ)) := by
  ext x
  change (∏ i : Fin (m + 1), f i (diffCoordFinEquiv m x i)) =
    f 0 (x 0) * ∏ j : Fin m, f j.succ (x j.succ - x j.castSucc)
  rw [Fin.prod_univ_succ]; rfl

/-- **Translation Factorization on `diffLift` (`S0DiffConfig m`):**
`W (diffLiftS0CLM m F₀ G) = (∫ u, F₀ u) * W (diffLiftS0CLM m unitGauss4D G)`. -/
theorem translation_invariant_diffLift_S0 {m : ℕ} (W : S0Config (m + 1) →L[ℂ] ℂ)
    (hinv : ∀ (a : Momentum) (Φ : S0Config (m + 1)), W (transS0Config (m + 1) a Φ) = W Φ)
    (F₀ : TestFn4D) (G : S0DiffConfig m) :
    W (diffLiftS0CLM m F₀ G) = (∫ u : Momentum, F₀ u) * W (diffLiftS0CLM m unitGauss4D G) := by
  let L : TestFn4D →L[ℂ] S0Config (m + 1) :=
    { toFun := fun f => ⟨diffLift m f G.1, diffLift_mem_zeroAtCoincidences f G.2⟩
      map_add' := fun f₁ f₂ => Subtype.ext (map_add (diffLiftLeftCLM m G.1) f₁ f₂)
      map_smul' := fun c f => Subtype.ext (map_smul (diffLiftLeftCLM m G.1) c f)
      cont := (diffLiftLeftCLM m G.1).continuous.subtype_mk _ }
  let T_G : TestFn4D →L[ℂ] ℂ := W.comp L
  have hTG_inv : ∀ (a : Momentum) (f : TestFn4D), T_G (poincareTestAct (poincareTrans a) f) = T_G f := fun a f => by
    change W (L (poincareTestAct (poincareTrans a) f)) = W (L f)
    have hshift : L (poincareTestAct (poincareTrans a) f) = transS0Config (m + 1) a (L f) := by
      apply Subtype.ext; ext x
      change diffLift m (poincareTestAct (poincareTrans a) f) G.1 x =
        transConfigSchwartz (m + 1) a (diffLift m f G.1) x
      rw [diffLift_apply, transConfigSchwartz_apply, diffLift_apply, poincareTestAct_apply]
      have hrot : sl2Act (poincareTrans a).rot⁻¹ (x 0 - (poincareTrans a).trans) = x 0 - a := by
        simp [poincareTrans, sl2Act_one]
      have hdiff : (fun j : Fin m => (x j.succ - a) - (x j.castSucc - a)) =
          fun j : Fin m => x j.succ - x j.castSucc := funext fun j => by abel
      rw [hrot, hdiff]
    rw [hshift, hinv a]
  exact translation_invariant_testFn4D T_G hTG_inv integral_unitGauss4D F₀

/-- **Translation-Invariant Factorization Theorem on `S0Config (m + 1)`:**
For every translation-invariant `W : S0Config (m + 1) →L[ℂ] ℂ` and every `Φ : S0Config (m + 1)`
with `hM : diffMarginal m Φ.1 ∈ ZeroAtDiffCoincidences m`,
`W Φ = W (diffLiftS0CLM m unitGauss4D ⟨diffMarginal m Φ.1, hM⟩)`. -/
theorem translation_invariant_diffMarginal_S0 {m : ℕ} (W : S0Config (m + 1) →L[ℂ] ℂ)
    (hinv : ∀ (a : Momentum) (Φ : S0Config (m + 1)), W (transS0Config (m + 1) a Φ) = W Φ)
    (Φ : S0Config (m + 1)) (hM : diffMarginal m Φ.1 ∈ ZeroAtDiffCoincidences m) :
    W Φ = W (diffLiftS0CLM m unitGauss4D ⟨diffMarginal m Φ.1, hM⟩) := by
  obtain ⟨Wext, hWext⟩ := exists_s0_continuous_extension W
  obtain ⟨sW, C_W, -, hW_bd⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp Wext.toLinearMap) (continuous_norm.comp Wext.continuous)
  have hW_sum (ψ : SchwartzConfig (m + 1)) :
      ‖Wext ψ‖ ≤ (C_W : ℝ) * ∑ p ∈ sW, SchwartzMap.seminorm ℂ p.1 p.2 ψ := by
    have h1 : ‖Wext ψ‖ ≤ (C_W : ℝ) * (sW.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) ψ := by
      simpa [Seminorm.le_def, NNReal.smul_def, smul_eq_mul] using Seminorm.le_def.mp hW_bd ψ
    exact h1.trans (mul_le_mul_of_nonneg_left (finset_sup_schwartz_le_sum sW ψ) C_W.coe_nonneg)
  let I5 : ℝ := ∫ u : Momentum, (1 + ‖u‖)⁻¹ ^ 5
  have hI5_nn : 0 ≤ I5 := integral_nonneg fun _ => by positivity
  -- Continuous linear functional `J Ψ = ∫ u, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)`.
  choose CJ sJ hCJ_nn hJ_sn using fun p : ℕ × ℕ => seminorm_mulCoord0_trans_le m p.1 p.2
  let sJ_tot : Finset (ℕ × ℕ) := sW.biUnion sJ
  have hJ_pt (Ψ : SchwartzConfig (m + 1)) (u : Momentum) :
      ‖Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)‖ ≤
        ((C_W : ℝ) * (∑ p ∈ sW, CJ p) * (sJ_tot.card : ℝ) *
          (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) * (1 + ‖u‖)⁻¹ ^ 5 := by
    refine (hW_sum _).trans ?_
    have hsum : ∑ p ∈ sW, SchwartzMap.seminorm ℂ p.1 p.2 (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ) ≤
        ∑ p ∈ sW, CJ p * (1 + ‖u‖)⁻¹ ^ 5 * ((sJ_tot.card : ℝ) *
          (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) := by
      refine Finset.sum_le_sum fun p hp => (hJ_sn p u Ψ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCJ_nn p) (by positivity))
      calc ∑ q ∈ sJ p, SchwartzMap.seminorm ℂ q.1 q.2 Ψ
          ≤ ∑ q ∈ sJ_tot, SchwartzMap.seminorm ℂ q.1 q.2 Ψ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem sJ hp) (fun _ _ _ => apply_nonneg _ _)
        _ ≤ ∑ _q ∈ sJ_tot, (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ :=
            Finset.sum_le_sum fun q hq => Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) hq) Ψ
        _ = (sJ_tot.card : ℝ) * (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hsum C_W.coe_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hJ_int (Ψ : SchwartzConfig (m + 1)) :
      Integrable (fun u : Momentum => Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)) volume := by
    have hcont : Continuous fun u : Momentum => Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ) :=
      (Wext.comp (mulCoord0LeftCLM m Ψ)).continuous.comp (continuous_poincareTrans_testFn unitGauss4D)
    let M : ℝ := (C_W : ℝ) * (∑ p ∈ sW, CJ p) * (sJ_tot.card : ℝ) *
      (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ
    refine (integrable_inv_one_add_norm_pow5.const_mul M).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa only [M] using hJ_pt Ψ u)
  let J_lin : SchwartzConfig (m + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ => ∫ u : Momentum, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)
      map_add' := fun Ψ₁ Ψ₂ => by simp_rw [map_add]; exact integral_add (hJ_int Ψ₁) (hJ_int Ψ₂)
      map_smul' := fun c Ψ => by simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
  let J : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    ⟨J_lin, (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ).continuous_of_isBounded
      (norm_withSeminorms ℂ ℂ) J_lin fun _ => by
      let B : ℝ := (C_W : ℝ) * (∑ p ∈ sW, CJ p) * (sJ_tot.card : ℝ) * I5
      have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg C_W.coe_nonneg
        (Finset.sum_nonneg fun p _ => hCJ_nn p)) (Nat.cast_nonneg _)) hI5_nn
      refine ⟨sJ_tot, ⟨B, hB_nn⟩, Seminorm.le_def.mpr fun Ψ => ?_⟩
      change ‖∫ u : Momentum, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)‖ ≤
        B * (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ
      calc ‖∫ u : Momentum, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)‖
          ≤ ∫ u : Momentum, ‖Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Momentum, ((C_W : ℝ) * (∑ p ∈ sW, CJ p) * (sJ_tot.card : ℝ) *
              (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) * (1 + ‖u‖)⁻¹ ^ 5 :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_inv_one_add_norm_pow5.const_mul _) (ae_of_all _ (hJ_pt Ψ))
        _ = B * (sJ_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ := by
            rw [integral_const_mul]; dsimp only [B, I5]; ring⟩
  -- Continuous linear functional `K Ψ = ∫ u, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))`.
  choose CK sK hCK_nn hK_sn using fun p : ℕ × ℕ => seminorm_mulCoord0_shift_le m p.1 p.2
  let sK_tot : Finset (ℕ × ℕ) := sW.biUnion sK
  have hK_pt (Ψ : SchwartzConfig (m + 1)) (u : Momentum) :
      ‖Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))‖ ≤
        ((C_W : ℝ) * (∑ p ∈ sW, CK p) * (sK_tot.card : ℝ) *
          (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) * (1 + ‖u‖)⁻¹ ^ 5 := by
    refine (hW_sum _).trans ?_
    have hsum : ∑ p ∈ sW, SchwartzMap.seminorm ℂ p.1 p.2
          (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ)) ≤
        ∑ p ∈ sW, CK p * (1 + ‖u‖)⁻¹ ^ 5 * ((sK_tot.card : ℝ) *
          (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) := by
      refine Finset.sum_le_sum fun p hp => (hK_sn p u Ψ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCK_nn p) (by positivity))
      calc ∑ q ∈ sK p, SchwartzMap.seminorm ℂ q.1 q.2 Ψ
          ≤ ∑ q ∈ sK_tot, SchwartzMap.seminorm ℂ q.1 q.2 Ψ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem sK hp) (fun _ _ _ => apply_nonneg _ _)
        _ ≤ ∑ _q ∈ sK_tot, (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ :=
            Finset.sum_le_sum fun q hq => Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) hq) Ψ
        _ = (sK_tot.card : ℝ) * (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hsum C_W.coe_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hK_int (Ψ : SchwartzConfig (m + 1)) :
      Integrable (fun u : Momentum => Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))) volume := by
    have htrans_mod (u : Momentum) :
        transConfigSchwartz (m + 1) (-u) Ψ =
          (nPointMinkFourierPosCLE (m + 1)).symm
            (modulateSchwartz (nPointMinkFourierPosCLE (m + 1) Ψ) (fun _ => -u)) := by
      have h1 : nPointMinkFourierPosCLE (m + 1) (transConfigSchwartz (m + 1) (-u) Ψ) =
          modulateSchwartz (nPointMinkFourierPosCLE (m + 1) Ψ) (fun _ => -u) := by
        ext p
        rw [modulateSchwartz_apply, nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
        unfold nPointMinkFourierPos
        simp_rw [transConfigSchwartz_apply]
        rw [← MeasureTheory.integral_add_right_eq_self
          (fun x : Fin (m + 1) → Momentum =>
            Ψ (fun i => x i - (-u)) * Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (p k) (x k) : ℂ)))
          (fun _ : Fin (m + 1) => -u), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        have hsub : (fun i : Fin (m + 1) => (y + fun _ : Fin (m + 1) => -u) i - (-u)) = y :=
          funext fun i => by simp
        rw [hsub, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        simp only [phaseCLM_apply, ofRealConfig, ofRealVec, Pi.add_apply, minkowskiBilinC]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [minkowskiBilin, minkDot, Pi.add_apply, Pi.neg_apply, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
    have hcont : Continuous fun u : Momentum =>
        Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ)) := by
      simp_rw [htrans_mod]
      let T_mod : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
        (Wext.comp (mulCoord0CLM m unitGauss4D)).comp (nPointMinkFourierPosCLE (m + 1)).symm.toContinuousLinearMap
      exact (continuous_apply_modulateSchwartz T_mod (nPointMinkFourierPosCLE (m + 1) Ψ)).comp
        (continuous_pi fun _ => continuous_neg)
    let M : ℝ := (C_W : ℝ) * (∑ p ∈ sW, CK p) * (sK_tot.card : ℝ) *
      (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ
    refine (integrable_inv_one_add_norm_pow5.const_mul M).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa only [M] using hK_pt Ψ u)
  let K_lin : SchwartzConfig (m + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ => ∫ u : Momentum, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))
      map_add' := fun Ψ₁ Ψ₂ => by simp_rw [map_add]; exact integral_add (hK_int Ψ₁) (hK_int Ψ₂)
      map_smul' := fun c Ψ => by simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
  let K : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    ⟨K_lin, (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ).continuous_of_isBounded
      (norm_withSeminorms ℂ ℂ) K_lin fun _ => by
      let B : ℝ := (C_W : ℝ) * (∑ p ∈ sW, CK p) * (sK_tot.card : ℝ) * I5
      have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg C_W.coe_nonneg
        (Finset.sum_nonneg fun p _ => hCK_nn p)) (Nat.cast_nonneg _)) hI5_nn
      refine ⟨sK_tot, ⟨B, hB_nn⟩, Seminorm.le_def.mpr fun Ψ => ?_⟩
      change ‖∫ u : Momentum, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))‖ ≤
        B * (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ
      calc ‖∫ u : Momentum, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))‖
          ≤ ∫ u : Momentum, ‖Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Momentum, ((C_W : ℝ) * (∑ p ∈ sW, CK p) * (sK_tot.card : ℝ) *
              (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ) * (1 + ‖u‖)⁻¹ ^ 5 :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_inv_one_add_norm_pow5.const_mul _) (ae_of_all _ (hK_pt Ψ))
        _ = B * (sK_tot.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ := by
            rw [integral_const_mul]; dsimp only [B, I5]; ring⟩
  -- Step 1: `J = Wext` on all of `SchwartzConfig (m + 1)`.
  have hJ_eq : J = Wext := by
    refine temperedDist_ext_prodSchwartz fun f => ?_
    let slot0 : TestFn4D →L[ℂ] SchwartzConfig (m + 1) :=
      { toFun := fun h => prodSchwartz (Function.update f 0 h)
        map_add' := fun h₁ h₂ => by
          ext x
          change (∏ i : Fin (m + 1), Function.update f 0 (h₁ + h₂) i (x i)) =
            (∏ i : Fin (m + 1), Function.update f 0 h₁ i (x i)) +
            (∏ i : Fin (m + 1), Function.update f 0 h₂ i (x i))
          simp only [Fin.prod_univ_succ, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
            add_apply]; ring
        map_smul' := fun c h => by
          ext x
          change (∏ i : Fin (m + 1), Function.update f 0 (c • h) i (x i)) =
            c * (∏ i : Fin (m + 1), Function.update f 0 h i (x i))
          simp only [Fin.prod_univ_succ, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
            smul_apply, smul_eq_mul]; ring
        cont := continuous_prodSchwartz.comp (continuous_pi fun i => by
          by_cases hi : i = 0
          · subst hi; exact continuous_id.congr fun h => (Function.update_self 0 h f).symm
          · exact continuous_const.congr fun h => (Function.update_of_ne hi h f).symm) }
    have hmul_eq (u : Momentum) :
        mulCoord0CLM m (euclidTransTestFn u unitGauss4D) (prodSchwartz f) =
          slot0 (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u unitGauss4D) (f 0)) := by
      ext x
      rw [mulCoord0CLM_apply]
      change euclidTransTestFn u unitGauss4D (x 0) * (∏ i : Fin (m + 1), f i (x i)) =
        ∏ i : Fin (m + 1), Function.update f 0 (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u unitGauss4D) (f 0)) i (x i)
      simp only [Fin.prod_univ_succ, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        SchwartzMap.smulLeftCLM_apply_apply (euclidTransTestFn u unitGauss4D).hasTemperateGrowth, smul_eq_mul]
      ring
    change (∫ u : Momentum, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) (prodSchwartz f))) = Wext (prodSchwartz f)
    simp_rw [hmul_eq]
    have h1 := integral_testFn4D_mul_trans (Wext.comp slot0) unitGauss4D (f 0)
    rw [integral_unitGauss4D, one_mul] at h1
    have hupd : Function.update f 0 (f 0) = f := Function.update_eq_self 0 f
    simpa only [ContinuousLinearMap.comp_apply, slot0, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, hupd] using h1
  -- Step 2: `K = Wext.comp ((diffLiftCLM m unitGauss4D).comp (diffMarginal m))` on all of `SchwartzConfig (m + 1)`.
  let R : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    Wext.comp ((diffLiftCLM m unitGauss4D).comp (diffMarginal m))
  have hK_eq : K = R := by
    have hcomp : K.comp (schwartzCompCLE (diffCoordFinEquiv m)).toContinuousLinearMap =
        R.comp (schwartzCompCLE (diffCoordFinEquiv m)).toContinuousLinearMap := by
      refine temperedDist_ext_prodSchwartz fun f => ?_
      change K (schwartzCompCLE (diffCoordFinEquiv m) (prodSchwartz f)) =
        R (schwartzCompCLE (diffCoordFinEquiv m) (prodSchwartz f))
      rw [schwartzCompCLE_diffCoordFinEquiv_prodSchwartz]
      let F₀ : TestFn4D := f 0
      let G : SchwartzConfig m := prodSchwartz (fun j : Fin m => f j.succ)
      have hshift (u : Momentum) :
          mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) (diffLift m F₀ G)) =
            diffLiftLeftCLM m G (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn (-u) F₀) unitGauss4D) := by
        ext x
        simp only [mulCoord0CLM_apply, transConfigSchwartz_apply, diffLiftLeftCLM_apply, diffLift_apply,
          SchwartzMap.smulLeftCLM_apply_apply (euclidTransTestFn (-u) F₀).hasTemperateGrowth, smul_eq_mul,
          euclidTransTestFn_apply]
        have hdiff : (fun j : Fin m => (x j.succ - (-u)) - (x j.castSucc - (-u))) =
            fun j : Fin m => x j.succ - x j.castSucc := funext fun j => by abel
        rw [hdiff]; ring
      change (∫ u : Momentum, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) (diffLift m F₀ G)))) =
        Wext (diffLift m unitGauss4D (diffMarginal m (diffLift m F₀ G)))
      simp_rw [hshift]
      have hneg : (∫ u : Momentum, Wext (diffLiftLeftCLM m G (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn (-u) F₀) unitGauss4D))) =
          ∫ u : Momentum, Wext (diffLiftLeftCLM m G (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u F₀) unitGauss4D)) :=
        MeasureTheory.integral_neg_eq_self (fun u : Momentum =>
          Wext (diffLiftLeftCLM m G (SchwartzMap.smulLeftCLM ℂ (euclidTransTestFn u F₀) unitGauss4D))) volume
      rw [hneg]
      have h1 := integral_testFn4D_mul_trans (Wext.comp (diffLiftLeftCLM m G)) F₀ unitGauss4D
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [h1, diffMarginal_diffLift,
        show diffLift m unitGauss4D ((∫ u : Momentum, F₀ u) • G) =
          (∫ u : Momentum, F₀ u) • diffLift m unitGauss4D G from
          map_smul (diffLiftCLM m unitGauss4D) (∫ u : Momentum, F₀ u) G,
        map_smul, smul_eq_mul]
      rfl
    ext Ψ
    have := congrArg (fun T : SchwartzConfig (m + 1) →L[ℂ] ℂ =>
      T ((schwartzCompCLE (diffCoordFinEquiv m)).symm Ψ)) hcomp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using this
  -- Step 3: On `Φ : S0Config (m + 1)`, `J Φ.1 = K Φ.1` by translation invariance of `W` on `S0Config (m + 1)`.
  have hJK : J Φ.1 = K Φ.1 := by
    change (∫ u : Momentum, Wext (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Φ.1)) =
      ∫ u : Momentum, Wext (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Φ.1))
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hmem : mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Φ.1 ∈ ZeroAtCoincidences (m + 1) :=
      mulCoord0CLM_mem_zeroAtCoincidences _ Φ.2
    let ψ : S0Config (m + 1) := ⟨mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Φ.1, hmem⟩
    have htrans_eq : mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Φ.1) =
        (transS0Config (m + 1) (-u) ψ).1 := by
      ext x
      change mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Φ.1) x =
        transConfigSchwartz (m + 1) (-u) (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Φ.1) x
      rw [mulCoord0CLM_apply, transConfigSchwartz_apply, transConfigSchwartz_apply,
        mulCoord0CLM_apply, euclidTransTestFn_apply, sub_neg_eq_add, add_sub_cancel_right]
    rw [htrans_eq, hWext (transS0Config (m + 1) (-u) ψ), hinv (-u) ψ, ← hWext ψ]
  calc W Φ = Wext Φ.1 := (hWext Φ).symm
    _ = J Φ.1 := congrArg (fun T : SchwartzConfig (m + 1) →L[ℂ] ℂ => T Φ.1) hJ_eq.symm
    _ = K Φ.1 := hJK
    _ = R Φ.1 := congrArg (fun T : SchwartzConfig (m + 1) →L[ℂ] ℂ => T Φ.1) hK_eq
    _ = W (diffLiftS0CLM m unitGauss4D ⟨diffMarginal m Φ.1, hM⟩) :=
        hWext (diffLiftS0CLM m unitGauss4D ⟨diffMarginal m Φ.1, hM⟩)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
