/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSDerivBounds4D

/-!
# Schwartz Translation Continuity and Slot Multilinearity of `osEmbed1975`

Establishes the Schwartz-space regularity and slot-multilinearity needed to differentiate
and vary `osEmbed1975 E` continuously along Euclidean time and space shifts:

1. `seminorm_thetaTestFn_le`: Schwartz seminorm contraction under Euclidean time reflection.
2. `seminorm_euclidTransTestFn_sub_le` & `continuous_euclidTransTestFn`: Lipschitz seminorm
   estimate and Schwartz continuity of `a ↦ euclidTransTestFn a f`.
3. `norm_osEmbed_single_le_seminorms`: uniform Schwartz seminorm bound for fixed-length
   strictly time-ordered words from total-order `(E0')`.
4. `osEmbed_single_slot_add` & `osEmbed_single_slot_smul`: multilinearity of `osEmbed1975 E`
   in each slot of a strictly time-ordered positive-time word.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-- Regularized 4D OS state vector in `OSHilbert1975 E`. -/
def regStateVec4D (E : OS1975SchwingerSystem4D) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ) :
    OSHilbert1975 E :=
  osEmbed1975 E (regStatePoly4D ε hε d α τ hτ y)

/-! ### Section 1: Seminorm Bounds for `thetaTestFn` and Translation Continuity -/

private def timeReflectLIE : Momentum ≃ₗᵢ[ℝ] Momentum where
  toFun := timeReflect4D
  map_add' x y := by ext μ; fin_cases μ <;> simp [timeReflect4D]; ring
  map_smul' c x := by ext μ; fin_cases μ <;> simp [timeReflect4D]
  invFun := timeReflect4D
  left_inv x := by ext μ; fin_cases μ <;> simp [timeReflect4D]
  right_inv x := by ext μ; fin_cases μ <;> simp [timeReflect4D]
  norm_map' x := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
        fin_cases μ
        · simpa [timeReflect4D, Real.norm_eq_abs] using norm_le_pi_norm x 0
        · simpa [timeReflect4D] using norm_le_pi_norm x 1
        · simpa [timeReflect4D] using norm_le_pi_norm x 2
        · simpa [timeReflect4D] using norm_le_pi_norm x 3
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => by
        fin_cases μ
        · have h := norm_le_pi_norm (timeReflect4D x) 0; simpa [timeReflect4D] using h
        · have h := norm_le_pi_norm (timeReflect4D x) 1; simpa [timeReflect4D] using h
        · have h := norm_le_pi_norm (timeReflect4D x) 2; simpa [timeReflect4D] using h
        · have h := norm_le_pi_norm (timeReflect4D x) 3; simpa [timeReflect4D] using h

lemma seminorm_thetaTestFn_le (k l : ℕ) (f : TestFn4D) :
    SchwartzMap.seminorm ℂ k l (thetaTestFn f) ≤ SchwartzMap.seminorm ℂ k l f := by
  refine SchwartzMap.seminorm_le_bound ℂ k l (thetaTestFn f) (apply_nonneg _ _) fun x => ?_
  have hfun : (⇑(thetaTestFn f) : Momentum → ℂ) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (⇑f ∘ (timeReflectLIE : Momentum → Momentum)) := by
    ext y; simp [thetaTestFn_apply, timeReflectLIE]
  rw [hfun]
  have hcd : ContDiff ℝ l (⇑f ∘ (timeReflectLIE : Momentum → Momentum)) :=
    (f.smooth l).comp timeReflectLIE.contDiff
  have h1 : ‖iteratedFDeriv ℝ l ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (⇑f ∘ (timeReflectLIE : Momentum → Momentum))) x‖ ≤
      ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ l (⇑f ∘ (timeReflectLIE : Momentum → Momentum)) x‖ := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hcd.contDiffAt (le_refl _)]
    exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have hconj_le : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  have h2 : ‖iteratedFDeriv ℝ l (⇑f ∘ (timeReflectLIE : Momentum → Momentum)) x‖ =
      ‖iteratedFDeriv ℝ l (⇑f) (timeReflectLIE x)‖ :=
    timeReflectLIE.norm_iteratedFDeriv_comp_right (⇑f) x l
  have hnx : ‖x‖ = ‖timeReflectLIE x‖ := (timeReflectLIE.norm_map x).symm
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (⇑f ∘ (timeReflectLIE : Momentum → Momentum))) x‖
      ≤ ‖x‖ ^ k * (1 * ‖iteratedFDeriv ℝ l (⇑f) (timeReflectLIE x)‖) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (pow_nonneg (norm_nonneg x) k)
        rw [h2]; exact mul_le_mul_of_nonneg_right hconj_le (norm_nonneg _)
    _ = ‖timeReflectLIE x‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f) (timeReflectLIE x)‖ := by rw [hnx, one_mul]
    _ ≤ SchwartzMap.seminorm ℂ k l f := SchwartzMap.le_seminorm ℂ k l f (timeReflectLIE x)

lemma seminorm_euclidTransTestFn_sub_le (k l : ℕ) (a b : Momentum) (f : TestFn4D) :
    SchwartzMap.seminorm ℂ k l (euclidTransTestFn a f - euclidTransTestFn b f) ≤
      ‖a - b‖ * (2 ^ k * (1 + ‖a‖ + ‖b‖) ^ k *
        (SchwartzMap.seminorm ℂ k (l + 1) f + SchwartzMap.seminorm ℂ 0 (l + 1) f)) := by
  refine SchwartzMap.seminorm_le_bound ℂ k l _ (by positivity) fun x => ?_
  let g : Momentum → ContinuousMultilinearMap ℝ (fun _ : Fin l => Momentum) ℂ := iteratedFDeriv ℝ l (⇑f)
  have hdiff : iteratedFDeriv ℝ l (⇑(euclidTransTestFn a f - euclidTransTestFn b f)) x =
      g (x - a) - g (x - b) := by
    have hfun : (⇑(euclidTransTestFn a f - euclidTransTestFn b f) : Momentum → ℂ) =
        (⇑(euclidTransTestFn a f) : Momentum → ℂ) - (⇑(euclidTransTestFn b f) : Momentum → ℂ) := by
      ext y; simp
    rw [hfun, iteratedFDeriv_sub_apply ((euclidTransTestFn a f).smooth l).contDiffAt
      ((euclidTransTestFn b f).smooth l).contDiffAt]
    have ha : (⇑(euclidTransTestFn a f) : Momentum → ℂ) = fun y => f (y - a) :=
      funext fun y => euclidTransTestFn_apply a f y
    have hb : (⇑(euclidTransTestFn b f) : Momentum → ℂ) = fun y => f (y - b) :=
      funext fun y => euclidTransTestFn_apply b f y
    rw [ha, hb, iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  rw [hdiff]
  let S : Set Momentum := segment ℝ (x - b) (x - a)
  have hconv : Convex ℝ S := convex_segment _ _
  have hbd_deriv : ∀ z ∈ S,
      ‖x‖ ^ k * ‖fderiv ℝ g z‖ ≤ 2 ^ k * (1 + ‖a‖ + ‖b‖) ^ k *
        (SchwartzMap.seminorm ℂ k (l + 1) f + SchwartzMap.seminorm ℂ 0 (l + 1) f) := by
    intro z hz
    rcases hz with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    have hx_eq : x = (t₁ • (x - b) + t₂ • (x - a)) + (t₁ • b + t₂ • a) := by
      have : t₁ • (x - b) + t₂ • (x - a) + (t₁ • b + t₂ • a) = (t₁ + t₂) • x := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [this, hsum, one_smul]
    have hshift_le : ‖t₁ • b + t₂ • a‖ ≤ ‖a‖ + ‖b‖ := by
      calc ‖t₁ • b + t₂ • a‖ ≤ ‖t₁ • b‖ + ‖t₂ • a‖ := norm_add_le _ _
        _ = t₁ * ‖b‖ + t₂ * ‖a‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
        _ ≤ 1 * ‖b‖ + 1 * ‖a‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
        _ = ‖a‖ + ‖b‖ := by ring
    have hnx : ‖x‖ ^ k ≤ 2 ^ k * (‖t₁ • (x - b) + t₂ • (x - a)‖ ^ k + (1 + ‖a‖ + ‖b‖) ^ k) := by
      have htri : ‖x‖ ≤ ‖t₁ • (x - b) + t₂ • (x - a)‖ + (1 + ‖a‖ + ‖b‖) := by
        calc ‖x‖ = ‖(t₁ • (x - b) + t₂ • (x - a)) + (t₁ • b + t₂ • a)‖ := congr_arg norm hx_eq
          _ ≤ ‖t₁ • (x - b) + t₂ • (x - a)‖ + ‖t₁ • b + t₂ • a‖ := norm_add_le _ _
          _ ≤ ‖t₁ • (x - b) + t₂ • (x - a)‖ + (1 + ‖a‖ + ‖b‖) := by linarith
      have hpow := pow_le_pow_left₀ (norm_nonneg x) htri k
      have hadd := add_pow_le (norm_nonneg (t₁ • (x - b) + t₂ • (x - a))) (by positivity : (0 : ℝ) ≤ 1 + ‖a‖ + ‖b‖) k
      have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      exact hpow.trans (hadd.trans (mul_le_mul_of_nonneg_right h2pow (by positivity)))
    have hfg : ‖fderiv ℝ g (t₁ • (x - b) + t₂ • (x - a))‖ =
        ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖ := by
      dsimp only [g]; rw [norm_fderiv_iteratedFDeriv]
    rw [hfg]
    have hk_le := SchwartzMap.le_seminorm ℂ k (l + 1) f (t₁ • (x - b) + t₂ • (x - a))
    have h0_le : ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖ ≤
        SchwartzMap.seminorm ℂ 0 (l + 1) f := by
      simpa using SchwartzMap.le_seminorm ℂ 0 (l + 1) f (t₁ • (x - b) + t₂ • (x - a))
    have hge1 : (1 : ℝ) ≤ (1 + ‖a‖ + ‖b‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg a, norm_nonneg b])
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖
        ≤ 2 ^ k * (‖t₁ • (x - b) + t₂ • (x - a)‖ ^ k + (1 + ‖a‖ + ‖b‖) ^ k) *
            ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖ :=
          mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
      _ = 2 ^ k * (‖t₁ • (x - b) + t₂ • (x - a)‖ ^ k * ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖ +
            (1 + ‖a‖ + ‖b‖) ^ k * ‖iteratedFDeriv ℝ (l + 1) (⇑f) (t₁ • (x - b) + t₂ • (x - a))‖) := by ring
      _ ≤ 2 ^ k * (1 * SchwartzMap.seminorm ℂ k (l + 1) f +
            (1 + ‖a‖ + ‖b‖) ^ k * SchwartzMap.seminorm ℂ 0 (l + 1) f) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · rw [one_mul]; exact hk_le
          · exact mul_le_mul_of_nonneg_left h0_le (by positivity)
      _ ≤ 2 ^ k * ((1 + ‖a‖ + ‖b‖) ^ k * SchwartzMap.seminorm ℂ k (l + 1) f +
            (1 + ‖a‖ + ‖b‖) ^ k * SchwartzMap.seminorm ℂ 0 (l + 1) f) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          exact mul_le_mul_of_nonneg_right hge1 (apply_nonneg _ _)
      _ = _ := by ring
  by_cases hx0 : ‖x‖ ^ k = 0
  · rw [hx0, zero_mul]; positivity
  · have hx_pos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) k) (Ne.symm hx0)
    set M : ℝ := 2 ^ k * (1 + ‖a‖ + ‖b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (l + 1) f + SchwartzMap.seminorm ℂ 0 (l + 1) f)
    have hdiff_g : ∀ z ∈ S, DifferentiableAt ℝ g z := fun z _ =>
      ((f.smooth (l + 1 : ℕ)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self l) z)
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_g
      (fun z hz => (le_div_iff₀' hx_pos).mpr (hbd_deriv z hz))
      (left_mem_segment ℝ (x - b) (x - a)) (right_mem_segment ℝ (x - b) (x - a))
    have hsub_norm : ‖(x - a) - (x - b)‖ = ‖a - b‖ := by
      rw [show (x - a) - (x - b) = -(a - b) by abel, norm_neg]
    rw [hsub_norm] at hmvt
    calc ‖x‖ ^ k * ‖g (x - a) - g (x - b)‖
        ≤ ‖x‖ ^ k * (M / ‖x‖ ^ k * ‖a - b‖) := mul_le_mul_of_nonneg_left hmvt hx_pos.le
      _ = ‖a - b‖ * M := by field_simp [hx_pos.ne']

lemma continuous_euclidTransTestFn (f : TestFn4D) :
    Continuous (fun a : Momentum => euclidTransTestFn a f) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, (schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _]
  rintro ⟨k, l⟩ ε hε
  set M : ℝ := 2 ^ k * (2 + 2 * ‖a‖) ^ k *
    (SchwartzMap.seminorm ℂ k (l + 1) f + SchwartzMap.seminorm ℂ 0 (l + 1) f)
  have hM_nn : 0 ≤ M := by positivity
  let δ : ℝ := min 1 (ε / (M + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds a hδ) fun b hb => ?_
  have hba : ‖b - a‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hb
  have hba1 : ‖b - a‖ ≤ 1 := (hba.trans_le (min_le_left _ _)).le
  have hnb : ‖b‖ ≤ ‖a‖ + 1 := by
    calc ‖b‖ = ‖(b - a) + a‖ := by abel_nf
      _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ := by linarith
      _ = ‖a‖ + 1 := by ring
  change SchwartzMap.seminorm ℂ k l (euclidTransTestFn b f - euclidTransTestFn a f) < ε
  refine (seminorm_euclidTransTestFn_sub_le k l b a f).trans_lt ?_
  have hle : 2 ^ k * (1 + ‖b‖ + ‖a‖) ^ k *
      (SchwartzMap.seminorm ℂ k (l + 1) f + SchwartzMap.seminorm ℂ 0 (l + 1) f) ≤ M := by
    have hpow : (1 + ‖b‖ + ‖a‖) ^ k ≤ (2 + 2 * ‖a‖) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    dsimp only [M]; gcongr
  have hlt : ‖b - a‖ * M < ε := by
    have h1 : ‖b - a‖ < ε / (M + 1) := hba.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp h1
    nlinarith [norm_nonneg (b - a)]
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt hlt

/-! ### Section 2: Multilinear Continuity & Slot Identities for `osEmbed1975` -/

private lemma seminorm_prodSchwartz_le_of_Iic_sum {m M : ℕ} (hm : 0 < m) (f : Fin m → TestFn4D)
    {q : ℕ × ℕ} (hq : q ∈ Finset.Iic M ×ˢ Finset.Iic M) :
    SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f) ≤
      ((m + 1 : ℕ) : ℝ) ^ (M + 1) *
        ∏ i : Fin m, ∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ p.1 p.2 (f i) := by
  have hq1 : q.1 ≤ M := Finset.mem_Iic.mp (Finset.mem_product.mp hq).1
  have hq2 : q.2 ≤ M := Finset.mem_Iic.mp (Finset.mem_product.mp hq).2
  set P : ℝ := ∏ i : Fin m, ∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ p.1 p.2 (f i)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ =>
    Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) (f i)
  have hmu (j₀ : Fin m) (μ : Fin q.2 → Fin m) :
      (∏ i : Fin m, SchwartzMap.seminorm ℂ (if i = j₀ then q.1 else 0)
        (Finset.univ.filter (fun r => μ r = i)).card (f i)) ≤ P := by
    refine Finset.prod_le_prod (fun i _ => apply_nonneg (SchwartzMap.seminorm ℂ _ _) (f i)) fun i _ => ?_
    have hki : (if i = j₀ then q.1 else 0) ≤ M := by split_ifs; exact hq1; exact Nat.zero_le _
    have hli : (Finset.univ.filter (fun r : Fin q.2 => μ r = i)).card ≤ M :=
      (Finset.card_le_univ _).trans (by simpa using hq2)
    have hmem : (if i = j₀ then q.1 else 0, (Finset.univ.filter (fun r : Fin q.2 => μ r = i)).card) ∈
        Finset.Iic M ×ˢ Finset.Iic M := Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hki, Finset.mem_Iic.mpr hli⟩
    let sn : ℕ × ℕ → ℝ := fun p => SchwartzMap.seminorm ℂ p.1 p.2 (f i)
    change sn (if i = j₀ then q.1 else 0, (Finset.univ.filter (fun r : Fin q.2 => μ r = i)).card) ≤
      ∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, sn p
    exact Finset.single_le_sum (fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) (f i)) hmem
  have hstep2 : ∑ j₀ : Fin m, ∑ μ : Fin q.2 → Fin m,
      (∏ i : Fin m, SchwartzMap.seminorm ℂ (if i = j₀ then q.1 else 0)
        (Finset.univ.filter (fun r => μ r = i)).card (f i)) ≤ ((m : ℕ) : ℝ) ^ (q.2 + 1) * P := by
    refine (Finset.sum_le_sum fun j₀ _ => Finset.sum_le_sum fun μ _ => hmu j₀ μ).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]; congr 1; push_cast; rw [pow_succ']
  have hpow : ((m : ℕ) : ℝ) ^ (q.2 + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (M + 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ m) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos m) (Nat.add_le_add_right hq2 1))
  exact ((seminorm_prodSchwartz_le_sum hm q.1 q.2 f).trans hstep2).trans
    (mul_le_mul_of_nonneg_right hpow hP_nn)

/-- Uniform Schwartz seminorm bound for `‖osEmbed1975 E (Finsupp.single l 1)‖` on strictly ordered
words of fixed length `n`. -/
lemma norm_osEmbed_single_le_seminorms (E : OS1975SchwingerSystem4D) (n : ℕ) :
    ∃ (C : ℝ) (s : ℕ), 0 ≤ C ∧
      ∀ (l : OrderedOSWord) (hlen : l.1.length = n),
        ‖osEmbed1975 E (Finsupp.single l 1)‖ ≤
          C * ∏ i : Fin n, ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s,
            SchwartzMap.seminorm ℂ p.1 p.2 (l.1[i.1]'(hlen.symm ▸ i.isLt)).1 := by
  obtain ⟨C₁, C₂, β, s, hC₁, hC₂, _hβ, hE0'⟩ := E.linear_growth
  let M : ℕ := s * (2 * n)
  let K : ℝ := Real.sqrt (C₁ * C₂ ^ (2 * n) * ((Nat.factorial (2 * n) : ℝ) ^ β) *
    (((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ (M + 1)))
  refine ⟨K, M, Real.sqrt_nonneg _, fun l hlen => ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) _))
  rw [osEmbed1975_norm_sq, osInner1975_single_single, star_one, one_mul, one_mul, mul_pow,
    Real.sq_sqrt (by positivity)]
  refine (Complex.re_le_norm _).trans ?_
  let f2n : Fin (2 * n) → TestFn4D := fun i =>
    if hi : i.1 < n then thetaTestFn (l.1[n - 1 - i.1]'(by omega)).1
    else (l.1[i.1 - n]'(by omega)).1
  have hlen2 : (osWordReflect l.1 ++ l.1.map Subtype.val).length = 2 * n := by
    simp [osWordReflect, hlen]; omega
  have hf2n_eq : ∀ i : Fin (osWordReflect l.1 ++ l.1.map Subtype.val).length,
      (osWordReflect l.1 ++ l.1.map Subtype.val)[i.1] = f2n (i.cast hlen2) := fun i => by
    by_cases hi : i.1 < n
    · have hlu : i.1 < (osWordReflect l.1).length := by simp [osWordReflect, hlen]; exact hi
      rw [List.getElem_append_left hlu]; dsimp only [f2n]; rw [dif_pos (by simpa using hi)]
      simp only [osWordReflect, List.getElem_map, List.getElem_reverse, hlen]; rfl
    · have hge : (osWordReflect l.1).length ≤ i.1 := by simp [osWordReflect, hlen]; omega
      rw [List.getElem_append_right hge]; dsimp only [f2n]; rw [dif_neg (by simpa using hi)]
      simp only [osWordReflect, List.length_map, List.length_reverse, hlen, List.getElem_map]; rfl
  have hmem2n : prodSchwartz f2n ∈ ZeroAtCoincidences (2 * n) :=
    prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen2
      (orderedReflectAppend_mem_zeroAtCoincidences l l) hf2n_eq
  have heval : evalOrderedPair E.S l l = E.S (2 * n) ⟨prodSchwartz f2n, hmem2n⟩ :=
    evalS0List_eq_of_len_eq E.S hlen2 _ f2n _ hmem2n hf2n_eq
  rw [heval]
  refine (hE0' (2 * n) f2n hmem2n).trans ?_
  rw [mul_assoc (C₁ * C₂ ^ (2 * n) * ((Nat.factorial (2 * n) : ℝ) ^ β))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hn0 : n = 0
  · subst hn0
    have hsn0 : SchwartzMap.seminorm ℂ 0 0 (prodSchwartz f2n) ≤ 1 := by
      refine SchwartzMap.seminorm_le_bound ℂ 0 0 _ zero_le_one fun x => ?_
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      change ‖(∏ i : Fin 0, f2n i (x i))‖ ≤ 1; simp
    have hI0 : Finset.Iic (0 : ℕ) ×ˢ Finset.Iic (0 : ℕ) = {(0, 0)} := by decide
    have hM0 : s * (2 * 0) = 0 := by simp
    change ∑ p ∈ Finset.Iic (s * (2 * 0)) ×ˢ Finset.Iic (s * (2 * 0)), _ ≤ _
    rw [hM0, hI0, Finset.sum_singleton]
    simpa [M] using hsn0
  · have h2n_pos : 0 < 2 * n := by omega
    let g : Fin n → ℝ := fun j =>
      ∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ p.1 p.2 (l.1[j.1]'(hlen.symm ▸ j.isLt)).1
    have hprod_2n : (∏ i : Fin (2 * n), ∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ p.1 p.2 (f2n i)) ≤
        (∏ j : Fin n, g j) ^ 2 := by
      have hslot (i : Fin (2 * n)) :
          (∑ p ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ p.1 p.2 (f2n i)) ≤
            g (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩) := by
        dsimp only [f2n, g]; split_ifs with hi
        · exact Finset.sum_le_sum fun p _ => seminorm_thetaTestFn_le p.1 p.2 _
        · exact le_rfl
      refine (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) _)
        fun i _ => hslot i).trans_eq ?_
      have hsplit : (∏ i : Fin (2 * n), g (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩)) =
          ∏ i : Fin (n + n), g (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩) :=
        Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ => rfl
      rw [hsplit, Fin.prod_univ_add, sq]
      congr 1
      · let rev : Fin n ≃ Fin n :=
          Equiv.ofBijective (fun j : Fin n => (⟨n - 1 - j.1, by omega⟩ : Fin n))
            ⟨fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega),
             fun j => ⟨⟨n - 1 - j.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
        exact Fintype.prod_equiv rev _ _ fun j => by
          simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, rev]; rfl
      · exact Finset.prod_congr rfl fun j _ => by simp
    have hterm (q : ℕ × ℕ) (hq : q ∈ Finset.Iic M ×ˢ Finset.Iic M) :
        SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n) ≤
          ((2 * n + 1 : ℕ) : ℝ) ^ (M + 1) * (∏ j : Fin n, g j) ^ 2 :=
      (seminorm_prodSchwartz_le_of_Iic_sum h2n_pos f2n hq).trans
        (mul_le_mul_of_nonneg_left hprod_2n (by positivity))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_product, Nat.card_Iic, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)

/-- Positive-time test function addition. -/
def posAdd (f g : PosTestFn4D) : PosTestFn4D :=
  ⟨f.1 + g.1, fun x hx => by simp [f.2 x hx, g.2 x hx]⟩

/-- Positive-time test function scalar multiplication. -/
def posSmul (c : ℂ) (f : PosTestFn4D) : PosTestFn4D :=
  ⟨c • f.1, fun x hx => by simp [f.2 x hx]⟩

private lemma prodSchwartz_update_add {n : ℕ} (f : Fin n → TestFn4D) (i : Fin n) (a b : TestFn4D) :
    prodSchwartz (Function.update f i (a + b)) =
      prodSchwartz (Function.update f i a) + prodSchwartz (Function.update f i b) := by
  ext x
  change (∏ j : Fin n, Function.update f i (a + b) j (x j)) =
    (∏ j : Fin n, Function.update f i a j (x j)) + (∏ j : Fin n, Function.update f i b j (x j))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self, Function.update_self, add_apply]
  have hrest (g : TestFn4D) :
      ∏ j ∈ Finset.univ.erase i, Function.update f i g j (x j) = ∏ j ∈ Finset.univ.erase i, f j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, hrest, hrest]; ring

private lemma prodSchwartz_update_smul {n : ℕ} (f : Fin n → TestFn4D) (i : Fin n) (c : ℂ) (a : TestFn4D) :
    prodSchwartz (Function.update f i (c • a)) = c • prodSchwartz (Function.update f i a) := by
  ext x
  change (∏ j : Fin n, Function.update f i (c • a) j (x j)) =
    c * (∏ j : Fin n, Function.update f i a j (x j))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self, smul_apply, smul_eq_mul]
  have hrest (g : TestFn4D) :
      ∏ j ∈ Finset.univ.erase i, Function.update f i g j (x j) = ∏ j ∈ Finset.univ.erase i, f j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, hrest]; ring

lemma isOrderedPosWord_set_posAdd (l : OSWord) (k : ℕ) (hk : k < l.length) (a b : PosTestFn4D)
    (ha : IsOrderedPosWord (l.set k a)) (hb : IsOrderedPosWord (l.set k b)) :
    IsOrderedPosWord (l.set k (posAdd a b)) := by
  intro x hx
  have h1 : prodSchwartz (fun i : Fin (l.set k (posAdd a b)).length => ((l.set k (posAdd a b))[i.1]).1) x =
      prodSchwartz (fun i : Fin (l.set k a).length => ((l.set k a)[i.1]).1) (fun i => x (i.cast (by simp))) +
      prodSchwartz (fun i : Fin (l.set k b).length => ((l.set k b)[i.1]).1) (fun i => x (i.cast (by simp))) := by
    let f : Fin l.length → TestFn4D := fun i => (l[i.1]).1
    have hset (g : PosTestFn4D) (y : Fin (l.set k g).length → Momentum) :
        prodSchwartz (fun i : Fin (l.set k g).length => ((l.set k g)[i.1]).1) y =
          prodSchwartz (Function.update f ⟨k, hk⟩ g.1) (fun i => y (i.cast List.length_set.symm)) := by
      change (∏ i : Fin (l.set k g).length, _) = ∏ i : Fin l.length, _
      refine Fintype.prod_equiv (finCongr List.length_set) _ _ fun i => ?_
      by_cases hi : i.1 = k
      · have hcast : finCongr List.length_set i = ⟨k, hk⟩ := Fin.ext hi
        have hi_eq : i = ⟨k, by rw [List.length_set]; exact hk⟩ := Fin.ext hi
        rw [hcast, Function.update_self]; simp [hi_eq, List.getElem_set_self]
      · have hne : i.cast List.length_set ≠ ⟨k, hk⟩ := fun h => hi (congr_arg Fin.val h)
        change ((l.set k g)[i.1]).1 (y i) = Function.update f ⟨k, hk⟩ g.1 (i.cast List.length_set) (y (i.cast List.length_set |>.cast List.length_set.symm))
        rw [List.getElem_set_of_ne (Ne.symm hi), Function.update_of_ne hne]; rfl
    rw [hset (posAdd a b) x, hset a, hset b, show (posAdd a b).1 = a.1 + b.1 from rfl, prodSchwartz_update_add]
    rfl
  rw [h1]
  have hxa : ¬ IsStrictlyOrderedPos (fun i : Fin (l.set k a).length => x (i.cast (by simp))) :=
    fun h => hx ⟨fun i => h.1 (i.cast (by simp)), fun i j hij => h.2 (i.cast (by simp)) (j.cast (by simp)) hij⟩
  have hxb : ¬ IsStrictlyOrderedPos (fun i : Fin (l.set k b).length => x (i.cast (by simp))) :=
    fun h => hx ⟨fun i => h.1 (i.cast (by simp)), fun i j hij => h.2 (i.cast (by simp)) (j.cast (by simp)) hij⟩
  rw [ha _ hxa, hb _ hxb, add_zero]

lemma isOrderedPosWord_set_posSmul (l : OSWord) (k : ℕ) (hk : k < l.length) (c : ℂ) (a : PosTestFn4D)
    (ha : IsOrderedPosWord (l.set k a)) :
    IsOrderedPosWord (l.set k (posSmul c a)) := by
  intro x hx
  have h1 : prodSchwartz (fun i : Fin (l.set k (posSmul c a)).length => ((l.set k (posSmul c a))[i.1]).1) x =
      c * prodSchwartz (fun i : Fin (l.set k a).length => ((l.set k a)[i.1]).1) (fun i => x (i.cast (by simp))) := by
    let f : Fin l.length → TestFn4D := fun i => (l[i.1]).1
    have hset (g : PosTestFn4D) (y : Fin (l.set k g).length → Momentum) :
        prodSchwartz (fun i : Fin (l.set k g).length => ((l.set k g)[i.1]).1) y =
          prodSchwartz (Function.update f ⟨k, hk⟩ g.1) (fun i => y (i.cast List.length_set.symm)) := by
      change (∏ i : Fin (l.set k g).length, _) = ∏ i : Fin l.length, _
      refine Fintype.prod_equiv (finCongr List.length_set) _ _ fun i => ?_
      by_cases hi : i.1 = k
      · have hcast : finCongr List.length_set i = ⟨k, hk⟩ := Fin.ext hi
        have hi_eq : i = ⟨k, by rw [List.length_set]; exact hk⟩ := Fin.ext hi
        rw [hcast, Function.update_self]; simp [hi_eq, List.getElem_set_self]
      · have hne : i.cast List.length_set ≠ ⟨k, hk⟩ := fun h => hi (congr_arg Fin.val h)
        change ((l.set k g)[i.1]).1 (y i) = Function.update f ⟨k, hk⟩ g.1 (i.cast List.length_set) (y (i.cast List.length_set |>.cast List.length_set.symm))
        rw [List.getElem_set_of_ne (Ne.symm hi), Function.update_of_ne hne]; rfl
    rw [hset (posSmul c a) x, hset a, show (posSmul c a).1 = c • a.1 from rfl, prodSchwartz_update_smul]
    rfl
  rw [h1]
  have hxa : ¬ IsStrictlyOrderedPos (fun i : Fin (l.set k a).length => x (i.cast (by simp))) :=
    fun h => hx ⟨fun i => h.1 (i.cast (by simp)), fun i j hij => h.2 (i.cast (by simp)) (j.cast (by simp)) hij⟩
  rw [ha _ hxa, mul_zero]

private lemma evalS0List_set_add (E : OS1975SchwingerSystem4D) (l : List TestFn4D)
    (k : ℕ) (hk : k < l.length) (a b : TestFn4D)
    (ha : prodSchwartz (fun i : Fin (l.set k a).length => (l.set k a)[i.1]) ∈ ZeroAtCoincidences _)
    (hb : prodSchwartz (fun i : Fin (l.set k b).length => (l.set k b)[i.1]) ∈ ZeroAtCoincidences _)
    (hab : prodSchwartz (fun i : Fin (l.set k (a + b)).length => (l.set k (a + b))[i.1]) ∈ ZeroAtCoincidences _) :
    evalS0List E.S (l.set k (a + b)) hab = evalS0List E.S (l.set k a) ha + evalS0List E.S (l.set k b) hb := by
  let f : Fin l.length → TestFn4D := fun i => l[i.1]
  have hset (g : TestFn4D)
      (hg : prodSchwartz (fun i : Fin (l.set k g).length => (l.set k g)[i.1]) ∈ ZeroAtCoincidences _) :
      ∃ hg' : prodSchwartz (Function.update f ⟨k, hk⟩ g) ∈ ZeroAtCoincidences l.length,
        evalS0List E.S (l.set k g) hg = E.S l.length ⟨prodSchwartz (Function.update f ⟨k, hk⟩ g), hg'⟩ := by
    have hpt : ∀ i : Fin (l.set k g).length, (l.set k g)[i.1] = Function.update f ⟨k, hk⟩ g (i.cast List.length_set) := fun i => by
      by_cases hi : i.1 = k
      · have hcast : i.cast List.length_set = ⟨k, hk⟩ := Fin.ext hi
        rw [hcast, Function.update_self]; simp [hi]
      · have hne : i.cast List.length_set ≠ ⟨k, hk⟩ := fun h => hi (congr_arg Fin.val h)
        simp [List.getElem_set_of_ne (Ne.symm hi), Function.update_of_ne hne, f]
    have hmem : prodSchwartz (Function.update f ⟨k, hk⟩ g) ∈ ZeroAtCoincidences l.length :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq List.length_set hg hpt
    exact ⟨hmem, evalS0List_eq_of_len_eq E.S List.length_set _ _ hg hmem hpt⟩
  obtain ⟨ha', hEa⟩ := hset a ha
  obtain ⟨hb', hEb⟩ := hset b hb
  obtain ⟨hab', hEab⟩ := hset (a + b) hab
  rw [hEab, hEa, hEb, ← map_add]
  exact congr_arg (E.S l.length) (Subtype.ext (prodSchwartz_update_add f ⟨k, hk⟩ a b))

private lemma evalS0List_set_smul (E : OS1975SchwingerSystem4D) (l : List TestFn4D)
    (k : ℕ) (hk : k < l.length) (c : ℂ) (a : TestFn4D)
    (ha : prodSchwartz (fun i : Fin (l.set k a).length => (l.set k a)[i.1]) ∈ ZeroAtCoincidences _)
    (hca : prodSchwartz (fun i : Fin (l.set k (c • a)).length => (l.set k (c • a))[i.1]) ∈ ZeroAtCoincidences _) :
    evalS0List E.S (l.set k (c • a)) hca = c * evalS0List E.S (l.set k a) ha := by
  let f : Fin l.length → TestFn4D := fun i => l[i.1]
  have hset (g : TestFn4D)
      (hg : prodSchwartz (fun i : Fin (l.set k g).length => (l.set k g)[i.1]) ∈ ZeroAtCoincidences _) :
      ∃ hg' : prodSchwartz (Function.update f ⟨k, hk⟩ g) ∈ ZeroAtCoincidences l.length,
        evalS0List E.S (l.set k g) hg = E.S l.length ⟨prodSchwartz (Function.update f ⟨k, hk⟩ g), hg'⟩ := by
    have hpt : ∀ i : Fin (l.set k g).length, (l.set k g)[i.1] = Function.update f ⟨k, hk⟩ g (i.cast List.length_set) := fun i => by
      by_cases hi : i.1 = k
      · have hcast : i.cast List.length_set = ⟨k, hk⟩ := Fin.ext hi
        rw [hcast, Function.update_self]; simp [hi]
      · have hne : i.cast List.length_set ≠ ⟨k, hk⟩ := fun h => hi (congr_arg Fin.val h)
        simp [List.getElem_set_of_ne (Ne.symm hi), Function.update_of_ne hne, f]
    have hmem : prodSchwartz (Function.update f ⟨k, hk⟩ g) ∈ ZeroAtCoincidences l.length :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq List.length_set hg hpt
    exact ⟨hmem, evalS0List_eq_of_len_eq E.S List.length_set _ _ hg hmem hpt⟩
  obtain ⟨ha', hEa⟩ := hset a ha
  obtain ⟨hca', hEca⟩ := hset (c • a) hca
  rw [hEca, hEa, ← smul_eq_mul, ← map_smul]
  exact congr_arg (E.S l.length) (Subtype.ext (prodSchwartz_update_smul f ⟨k, hk⟩ c a))

private lemma append_map_set_eq (u : List TestFn4D) (l : OSWord) (k : ℕ) (g : PosTestFn4D) :
    u ++ (l.set k g).map Subtype.val = (u ++ l.map Subtype.val).set (u.length + k) g.1 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases hiu : i < u.length
    · have hne : u.length + k ≠ i := by omega
      rw [List.getElem_append_left hiu, List.getElem_set_of_ne hne, List.getElem_append_left hiu]
    · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
      rw [List.getElem_append_right hge, List.getElem_map]
      by_cases hik : i - u.length = k
      · have heq : u.length + k = i := by omega
        subst heq; simp [List.getElem_set_self]
      · have hne : u.length + k ≠ i := by omega
        rw [List.getElem_set_of_ne (Ne.symm hik), List.getElem_set_of_ne hne,
          List.getElem_append_right hge, List.getElem_map]

private lemma evalS0List_congr_list (S : ∀ n, S0Config n →L[ℂ] ℂ) {l₁ l₂ : List TestFn4D} (h : l₁ = l₂)
    (h₁ : prodSchwartz (fun i : Fin l₁.length => l₁[i.1]) ∈ ZeroAtCoincidences l₁.length) :
    ∃ h₂ : prodSchwartz (fun i : Fin l₂.length => l₂[i.1]) ∈ ZeroAtCoincidences l₂.length,
      evalS0List S l₁ h₁ = evalS0List S l₂ h₂ := by
  subst h; exact ⟨h₁, rfl⟩

lemma osEmbed_single_slot_add (E : OS1975SchwingerSystem4D) (l : OSWord) (k : ℕ) (hk : k < l.length)
    (a b : PosTestFn4D)
    (ha : IsOrderedPosWord (l.set k a)) (hb : IsOrderedPosWord (l.set k b)) :
    osEmbed1975 E (Finsupp.single ⟨l.set k (posAdd a b), isOrderedPosWord_set_posAdd l k hk a b ha hb⟩ 1) =
      osEmbed1975 E (Finsupp.single ⟨l.set k a, ha⟩ 1) +
        osEmbed1975 E (Finsupp.single ⟨l.set k b, hb⟩ 1) := by
  let wa : OrderedOSWord := ⟨l.set k a, ha⟩
  let wb : OrderedOSWord := ⟨l.set k b, hb⟩
  let wab : OrderedOSWord := ⟨l.set k (posAdd a b), isOrderedPosWord_set_posAdd l k hk a b ha hb⟩
  let P : OrderedBorchersAlg := Finsupp.single wab 1 - Finsupp.single wa 1 - Finsupp.single wb 1
  have hinner_right (u : OrderedOSWord) : osInner1975 E (Finsupp.single u 1) P = 0 := by
    have hlt : (osWordReflect u.1).length + k < (osWordReflect u.1 ++ l.map Subtype.val).length := by
      simp [List.length_append, hk]
    simp only [P, osInner1975_sub_right, osInner1975_single_single, star_one, one_mul]
    unfold evalOrderedPair
    obtain ⟨ha_mem, hwa⟩ := evalS0List_congr_list E.S (append_map_set_eq (osWordReflect u.1) l k a)
      (orderedReflectAppend_mem_zeroAtCoincidences u wa)
    obtain ⟨hb_mem, hwb⟩ := evalS0List_congr_list E.S (append_map_set_eq (osWordReflect u.1) l k b)
      (orderedReflectAppend_mem_zeroAtCoincidences u wb)
    obtain ⟨hab_mem, hwab⟩ := evalS0List_congr_list E.S
      (show osWordReflect u.1 ++ wab.1.map Subtype.val =
          (osWordReflect u.1 ++ l.map Subtype.val).set ((osWordReflect u.1).length + k) (a.1 + b.1) from
        append_map_set_eq (osWordReflect u.1) l k (posAdd a b))
      (orderedReflectAppend_mem_zeroAtCoincidences u wab)
    change evalS0List E.S _ _ - evalS0List E.S _ _ - evalS0List E.S _ _ = 0
    rw [hwab, hwa, hwb, evalS0List_set_add E _ _ hlt a.1 b.1 ha_mem hb_mem hab_mem]; ring
  have hP0 : osInner1975 E P P = 0 := by
    simp only [P, osInner1975_sub_left]
    rw [hinner_right, hinner_right, hinner_right]; ring
  have hsub0 : osEmbed1975 E P = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [osEmbed1975_norm_sq, hP0]; simp))
  simp only [P, map_sub] at hsub0
  exact sub_eq_zero.mp (by rw [sub_sub] at hsub0; exact hsub0)

lemma osEmbed_single_slot_smul (E : OS1975SchwingerSystem4D) (l : OSWord) (k : ℕ) (hk : k < l.length)
    (c : ℂ) (a : PosTestFn4D) (ha : IsOrderedPosWord (l.set k a)) :
    osEmbed1975 E (Finsupp.single ⟨l.set k (posSmul c a), isOrderedPosWord_set_posSmul l k hk c a ha⟩ 1) =
      c • osEmbed1975 E (Finsupp.single ⟨l.set k a, ha⟩ 1) := by
  let wa : OrderedOSWord := ⟨l.set k a, ha⟩
  let wca : OrderedOSWord := ⟨l.set k (posSmul c a), isOrderedPosWord_set_posSmul l k hk c a ha⟩
  let P : OrderedBorchersAlg := Finsupp.single wca 1 - c • Finsupp.single wa 1
  have hinner_right (u : OrderedOSWord) : osInner1975 E (Finsupp.single u 1) P = 0 := by
    have hlt : (osWordReflect u.1).length + k < (osWordReflect u.1 ++ l.map Subtype.val).length := by
      simp [List.length_append, hk]
    simp only [P, osInner1975_sub_right, osInner1975_smul_right, osInner1975_single_single, star_one, one_mul]
    unfold evalOrderedPair
    obtain ⟨ha_mem, hwa⟩ := evalS0List_congr_list E.S (append_map_set_eq (osWordReflect u.1) l k a)
      (orderedReflectAppend_mem_zeroAtCoincidences u wa)
    obtain ⟨hca_mem, hwca⟩ := evalS0List_congr_list E.S
      (show osWordReflect u.1 ++ wca.1.map Subtype.val =
          (osWordReflect u.1 ++ l.map Subtype.val).set ((osWordReflect u.1).length + k) (c • a.1) from
        append_map_set_eq (osWordReflect u.1) l k (posSmul c a))
      (orderedReflectAppend_mem_zeroAtCoincidences u wca)
    change evalS0List E.S _ _ - c * evalS0List E.S _ _ = 0
    rw [hwca, hwa, evalS0List_set_smul E _ _ hlt c a.1 ha_mem hca_mem]; ring
  have hP0 : osInner1975 E P P = 0 := by
    simp only [P, osInner1975_sub_left, osInner1975_smul_left]
    rw [hinner_right, hinner_right]; ring
  have hsub0 : osEmbed1975 E P = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [osEmbed1975_norm_sq, hP0]; simp))
  simp only [P, map_sub, map_smul] at hsub0
  exact sub_eq_zero.mp hsub0

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
