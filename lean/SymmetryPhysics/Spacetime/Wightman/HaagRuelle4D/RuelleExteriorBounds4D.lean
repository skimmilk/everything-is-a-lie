/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.RuelleDispersiveAux4D

/-!
# Pointwise Derivative Bounds for the Ruelle Stationary-Phase Exterior IBP

Extracts the two pointwise 0th/1st/2nd partial derivative bounds needed in the two-step
integration by parts outside the `|t|^{-1/2}` ball around the stationary point `p₀`:

1. **`psi_deriv_bounds`:** For `ψ_a(p) = (v₀ a - v_a(p)) / euc3Sq (v₀ - v(p))`,
   proves `|ψ_a(p)| ≤ K₀ r⁻¹`, `|∂_k ψ_a(p)| ≤ K₁ r⁻²`, and `|∂_l ∂_k ψ_a(p)| ≤ K₂ r⁻³`,
   where `r = √(euc3Sq (p - p₀))`.
2. **`cutoff_hout_deriv_bounds`:** For the smooth radial exterior cutoff
   `χ_out(p) = 1 - Real.smoothTransition (2 - euc3Sq (p - p₀) / ρ²)` and `h_out = χ_out * h₀`,
   proves `‖h_out(p)‖ ≤ H₀`, `‖∂_k h_out(p)‖ ≤ L₁ r⁻¹`, and `‖∂_l ∂_k h_out(p)‖ ≤ L₂ r⁻²`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-- Uniform `O(r⁻¹), O(r⁻²), O(r⁻³)` bounds on `ψ_a(p) = (v₀ a - v_a(p)) / euc3Sq (v₀ - v(p))`
and its 1st and 2nd coordinate partial derivatives at `p ∈ closedBall 0 R`. -/
lemma psi_deriv_bounds {m : ℝ} (hm : 0 < m) {R M₁ M₂ c₀ R_r : ℝ}
    (_hR_nn : 0 ≤ R) (hM₁_pos : 0 < M₁) (hM₂_nn : 0 ≤ M₂) (hc₀_pos : 0 < c₀) (hRr_pos : 0 < R_r)
    (hM₁_fderiv : ∀ (j : Fin 3) (q : Fin 3 → ℝ), q ∈ Metric.closedBall (0 : Fin 3 → ℝ) R →
      ‖fderiv ℝ (fun y => massVelocity hm y j) q‖ ≤ M₁)
    (hM₂_bd : ∀ (j k l : Fin 3) (q : Fin 3 → ℝ), q ∈ Metric.closedBall (0 : Fin 3 → ℝ) R →
      |coordDeriv3R l (coordDeriv3R k (fun y => massVelocity hm y j)) q| ≤ M₂)
    {p₀ p v₀ : Fin 3 → ℝ} (hp₀_ball : p₀ ∈ Metric.closedBall (0 : Fin 3 → ℝ) R)
    (hp_ball : p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R)
    (hp₀_vel : massVelocity hm p₀ = v₀)
    (hr_pos : 0 < Real.sqrt (euc3Sq (p - p₀)))
    (hr_le_Rr : Real.sqrt (euc3Sq (p - p₀)) ≤ R_r)
    (hQ_lb : c₀ * euc3Sq (p - p₀) ≤ euc3Sq (v₀ - massVelocity hm p)) :
    let r : ℝ := Real.sqrt (euc3Sq (p - p₀))
    let ψ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun a q => (v₀ a - massVelocity hm q a) * (euc3Sq (v₀ - massVelocity hm q))⁻¹
    let K₀ : ℝ := M₁ / c₀
    let K₁ : ℝ := M₁ / c₀ + 6 * M₁ ^ 3 / c₀ ^ 2
    let C_Q2 : ℝ := 6 * (M₁ ^ 2 + M₁ * R_r * M₂)
    let K₂ : ℝ := M₂ * c₀⁻¹ * R_r + 12 * M₁ ^ 3 * c₀⁻¹ ^ 2 + M₁ * C_Q2 * c₀⁻¹ ^ 2 + 72 * M₁ ^ 5 * c₀⁻¹ ^ 3
    (∀ a : Fin 3, |ψ a p| ≤ K₀ * r⁻¹) ∧
    (∀ a k : Fin 3, |coordDeriv3R k (ψ a) p| ≤ K₁ * r⁻¹ ^ 2) ∧
    (∀ a k l : Fin 3, |coordDeriv3R l (coordDeriv3R k (ψ a)) p| ≤ K₂ * r⁻¹ ^ 3) := by
  intro r ψ K₀ K₁ C_Q2 K₂
  let Δ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j q => v₀ j - massVelocity hm q j
  let Q : (Fin 3 → ℝ) → ℝ := fun q => euc3Sq (v₀ - massVelocity hm q)
  have hΔ_sm (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Δ j) :=
    contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_massVelocity hm))
  have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_euc3Sq.comp (contDiff_const.sub (contDiff_massVelocity hm))
  have hr_sq : r ^ 2 = euc3Sq (p - p₀) := Real.sq_sqrt (euc3Sq_nonneg _)
  have hQ_ge : c₀ * r ^ 2 ≤ Q p := by rw [hr_sq]; exact hQ_lb
  have hQ_pos : 0 < Q p := lt_of_lt_of_le (by positivity) hQ_ge
  have hQ_inv : (Q p)⁻¹ ≤ c₀⁻¹ * r⁻¹ ^ 2 := by
    calc (Q p)⁻¹ ≤ (c₀ * r ^ 2)⁻¹ := inv_anti₀ (by positivity) hQ_ge
      _ = c₀⁻¹ * r⁻¹ ^ 2 := by rw [mul_inv, inv_pow]
  have hΔ_bd (a : Fin 3) : |Δ a p| ≤ M₁ * r := by
    have hmv := (convex_closedBall (0 : Fin 3 → ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).contDiff.comp
        (contDiff_massVelocity hm)).differentiable (by simp) q)
      (fun q hq => hM₁_fderiv a q hq) hp₀_ball hp_ball
    have hnorm_le_r : ‖p - p₀‖ ≤ r := Real.le_sqrt_of_sq_le (norm_sq_le_euc3Sq _)
    have hΔ_eq : |Δ a p| = ‖massVelocity hm p a - massVelocity hm p₀ a‖ := by
      rw [hp₀_vel, Real.norm_eq_abs, abs_sub_comm]
    rw [hΔ_eq]; exact hmv.trans (mul_le_mul_of_nonneg_left hnorm_le_r hM₁_pos.le)
  have hv_diff (a : Fin 3) (q : Fin 3 → ℝ) : DifferentiableAt ℝ (fun y => massVelocity hm y a) q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).contDiff.comp
      (contDiff_massVelocity hm)).differentiable (by simp) q
  have hd1_Δ_eq (a k : Fin 3) (q : Fin 3 → ℝ) :
      coordDeriv3R k (Δ a) q = -coordDeriv3R k (fun y => massVelocity hm y a) q := by
    have hsub := coordDeriv3R_sub k (differentiableAt_const (c := v₀ a)) (hv_diff a q)
    have hc0 : coordDeriv3R k (fun _ => v₀ a) q = 0 := by change fderiv ℝ (fun _ => v₀ a) q _ = 0; simp
    change coordDeriv3R k (fun y => v₀ a - massVelocity hm y a) q = _
    rw [hsub, hc0, zero_sub]
  have hd1_Δ (a k : Fin 3) : |coordDeriv3R k (Δ a) p| ≤ M₁ := by
    rw [hd1_Δ_eq a k p, abs_neg]
    have he1 : ‖Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro l; by_cases hlk : l = k <;> simp [hlk]
    calc |coordDeriv3R k (fun q => massVelocity hm q a) p|
        = ‖fderiv ℝ (fun q => massVelocity hm q a) p (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))‖ := rfl
      _ ≤ ‖fderiv ℝ (fun q => massVelocity hm q a) p‖ * ‖Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * 1 := mul_le_mul (hM₁_fderiv a p hp_ball) he1 (norm_nonneg _) hM₁_pos.le
      _ = M₁ := mul_one _
  have hd2_Δ (a k l : Fin 3) : |coordDeriv3R l (coordDeriv3R k (Δ a)) p| ≤ M₂ := by
    have heq : coordDeriv3R k (Δ a) = fun q => -coordDeriv3R k (fun y => massVelocity hm y a) q :=
      funext (hd1_Δ_eq a k)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3R k (fun y => massVelocity hm y a)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).contDiff.comp
          (contDiff_massVelocity hm)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)))
    have h2 : coordDeriv3R l (coordDeriv3R k (Δ a)) p =
        -coordDeriv3R l (coordDeriv3R k (fun y => massVelocity hm y a)) p := by
      rw [heq]
      have hfd := (hsm.differentiable (by simp) p).hasFDerivAt.fun_neg.fderiv
      change fderiv ℝ (fun q => -coordDeriv3R k (fun y => massVelocity hm y a) q) p _ = _
      rw [hfd]; simp [coordDeriv3R]
    rw [h2, abs_neg]; exact hM₂_bd a k l p hp_ball
  have hQ_eq : Q = fun q => Δ 0 q * Δ 0 q + Δ 1 q * Δ 1 q + Δ 2 q * Δ 2 q := funext fun q => by
    unfold Q euc3Sq Δ; simp [Pi.sub_apply, sq]
  have hd1_Q_eq (k : Fin 3) (q : Fin 3 → ℝ) :
      coordDeriv3R k Q q = 2 * (Δ 0 q * coordDeriv3R k (Δ 0) q + Δ 1 q * coordDeriv3R k (Δ 1) q +
        Δ 2 q * coordDeriv3R k (Δ 2) q) := by
    have hd (a : Fin 3) : DifferentiableAt ℝ (Δ a) q := (hΔ_sm a).differentiable (by simp) q
    rw [hQ_eq,
      coordDeriv3R_add k (((hd 0).fun_mul (hd 0)).fun_add ((hd 1).fun_mul (hd 1))) ((hd 2).fun_mul (hd 2)),
      coordDeriv3R_add k ((hd 0).fun_mul (hd 0)) ((hd 1).fun_mul (hd 1)),
      coordDeriv3R_mul k (hd 0) (hd 0), coordDeriv3R_mul k (hd 1) (hd 1), coordDeriv3R_mul k (hd 2) (hd 2)]
    ring
  have hd1_Q (k : Fin 3) : |coordDeriv3R k Q p| ≤ 6 * M₁ ^ 2 * r := by
    rw [hd1_Q_eq k p]
    have hterm (a : Fin 3) : |Δ a p * coordDeriv3R k (Δ a) p| ≤ M₁ ^ 2 * r := by
      rw [abs_mul]
      calc |Δ a p| * |coordDeriv3R k (Δ a) p| ≤ (M₁ * r) * M₁ :=
            mul_le_mul (hΔ_bd a) (hd1_Δ a k) (abs_nonneg _) (by positivity)
        _ = M₁ ^ 2 * r := by ring
    calc |2 * (Δ 0 p * coordDeriv3R k (Δ 0) p + Δ 1 p * coordDeriv3R k (Δ 1) p + Δ 2 p * coordDeriv3R k (Δ 2) p)|
        ≤ 2 * (|Δ 0 p * coordDeriv3R k (Δ 0) p| + |Δ 1 p * coordDeriv3R k (Δ 1) p| + |Δ 2 p * coordDeriv3R k (Δ 2) p|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * (M₁ ^ 2 * r + M₁ ^ 2 * r + M₁ ^ 2 * r) := by linarith [hterm 0, hterm 1, hterm 2]
      _ = 6 * M₁ ^ 2 * r := by ring
  have hd2_Q (k l : Fin 3) : |coordDeriv3R l (coordDeriv3R k Q) p| ≤ C_Q2 := by
    have hfn : coordDeriv3R k Q = fun q => 2 * (Δ 0 q * coordDeriv3R k (Δ 0) q +
        Δ 1 q * coordDeriv3R k (Δ 1) q + Δ 2 q * coordDeriv3R k (Δ 2) q) := funext (hd1_Q_eq k)
    have hd_d1 (a : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3R k (Δ a)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        ((hΔ_sm a).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hdp (a : Fin 3) : DifferentiableAt ℝ (Δ a) p := (hΔ_sm a).differentiable (by simp) p
    have hdp1 (a : Fin 3) : DifferentiableAt ℝ (coordDeriv3R k (Δ a)) p := (hd_d1 a).differentiable (by simp) p
    have heq : coordDeriv3R l (coordDeriv3R k Q) p =
        2 * ((coordDeriv3R l (Δ 0) p * coordDeriv3R k (Δ 0) p + Δ 0 p * coordDeriv3R l (coordDeriv3R k (Δ 0)) p) +
             (coordDeriv3R l (Δ 1) p * coordDeriv3R k (Δ 1) p + Δ 1 p * coordDeriv3R l (coordDeriv3R k (Δ 1)) p) +
             (coordDeriv3R l (Δ 2) p * coordDeriv3R k (Δ 2) p + Δ 2 p * coordDeriv3R l (coordDeriv3R k (Δ 2)) p)) := by
      rw [hfn, coordDeriv3R_mul l (differentiableAt_const (c := (2 : ℝ)))
          ((((hdp 0).fun_mul (hdp1 0)).fun_add ((hdp 1).fun_mul (hdp1 1))).fun_add ((hdp 2).fun_mul (hdp1 2)))]
      have hc0 : coordDeriv3R l (fun _ => (2 : ℝ)) p = 0 := by change fderiv ℝ (fun _ => (2 : ℝ)) p _ = 0; simp
      rw [hc0, zero_mul, zero_add,
        coordDeriv3R_add l (((hdp 0).fun_mul (hdp1 0)).fun_add ((hdp 1).fun_mul (hdp1 1))) ((hdp 2).fun_mul (hdp1 2)),
        coordDeriv3R_add l ((hdp 0).fun_mul (hdp1 0)) ((hdp 1).fun_mul (hdp1 1)),
        coordDeriv3R_mul l (hdp 0) (hdp1 0), coordDeriv3R_mul l (hdp 1) (hdp1 1), coordDeriv3R_mul l (hdp 2) (hdp1 2)]
    rw [heq]
    have hta (a : Fin 3) : |coordDeriv3R l (Δ a) p * coordDeriv3R k (Δ a) p +
        Δ a p * coordDeriv3R l (coordDeriv3R k (Δ a)) p| ≤ M₁ ^ 2 + M₁ * R_r * M₂ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact (mul_le_mul (hd1_Δ a l) (hd1_Δ a k) (abs_nonneg _) hM₁_pos.le).trans_eq (sq M₁).symm
      · rw [abs_mul]
        exact mul_le_mul ((hΔ_bd a).trans (mul_le_mul_of_nonneg_left hr_le_Rr hM₁_pos.le)) (hd2_Δ a k l)
          (abs_nonneg _) (by positivity)
    calc |2 * _| ≤ 2 * (|coordDeriv3R l (Δ 0) p * coordDeriv3R k (Δ 0) p + Δ 0 p * coordDeriv3R l (coordDeriv3R k (Δ 0)) p| +
          |coordDeriv3R l (Δ 1) p * coordDeriv3R k (Δ 1) p + Δ 1 p * coordDeriv3R l (coordDeriv3R k (Δ 1)) p| +
          |coordDeriv3R l (Δ 2) p * coordDeriv3R k (Δ 2) p + Δ 2 p * coordDeriv3R l (coordDeriv3R k (Δ 2)) p|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C_Q2 := by dsimp only [C_Q2]; linarith [hta 0, hta 1, hta 2]
  have hd1_ψ_eq (a k : Fin 3) : coordDeriv3R k (ψ a) =ᶠ[𝓝 p]
      fun q => coordDeriv3R k (Δ a) q * (Q q)⁻¹ - Δ a q * coordDeriv3R k Q q * (Q q)⁻¹ ^ 2 := by
    have hopen : IsOpen {q : Fin 3 → ℝ | 0 < Q q} := isOpen_lt continuous_const hQ_sm.continuous
    filter_upwards [hopen.mem_nhds hQ_pos] with q hq
    have hda : DifferentiableAt ℝ (Δ a) q := (hΔ_sm a).differentiable (by simp) q
    have hdq : DifferentiableAt ℝ Q q := hQ_sm.differentiable (by simp) q
    change coordDeriv3R k (fun y => Δ a y * (Q y)⁻¹) q = _
    rw [coordDeriv3R_mul k hda (hdq.fun_inv hq.ne'), coordDeriv3R_inv k hdq hq.ne']
    field_simp [hq.ne']; ring
  refine ⟨fun a => ?_, fun a k => ?_, fun a k l => ?_⟩
  · change |Δ a p * (Q p)⁻¹| ≤ _; rw [abs_mul, abs_inv, abs_of_pos hQ_pos]
    calc |Δ a p| * (Q p)⁻¹ ≤ (M₁ * r) * (c₀⁻¹ * r⁻¹ ^ 2) :=
          mul_le_mul (hΔ_bd a) hQ_inv (by positivity) (by positivity)
      _ = K₀ * r⁻¹ := by dsimp only [K₀]; field_simp [hr_pos.ne']
  · rw [(hd1_ψ_eq a k).eq_of_nhds]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow, abs_inv, abs_of_pos hQ_pos]
    have ht1 : |coordDeriv3R k (Δ a) p| * (Q p)⁻¹ ≤ (M₁ / c₀) * r⁻¹ ^ 2 := by
      calc |coordDeriv3R k (Δ a) p| * (Q p)⁻¹ ≤ M₁ * (c₀⁻¹ * r⁻¹ ^ 2) :=
            mul_le_mul (hd1_Δ a k) hQ_inv (by positivity) hM₁_pos.le
        _ = (M₁ / c₀) * r⁻¹ ^ 2 := by ring
    have ht2 : |Δ a p| * |coordDeriv3R k Q p| * (Q p)⁻¹ ^ 2 ≤ (6 * M₁ ^ 3 / c₀ ^ 2) * r⁻¹ ^ 2 := by
      have hq2 : (Q p)⁻¹ ^ 2 ≤ (c₀⁻¹ * r⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_inv 2
      calc |Δ a p| * |coordDeriv3R k Q p| * (Q p)⁻¹ ^ 2
          ≤ ((M₁ * r) * (6 * M₁ ^ 2 * r)) * (c₀⁻¹ * r⁻¹ ^ 2) ^ 2 :=
            mul_le_mul (mul_le_mul (hΔ_bd a) (hd1_Q k) (abs_nonneg _) (by positivity)) hq2 (by positivity) (by positivity)
        _ = (6 * M₁ ^ 3 / c₀ ^ 2) * r⁻¹ ^ 2 := by field_simp [hr_pos.ne', hc₀_pos.ne']
    dsimp only [K₁]; linarith
  · have heq1 : coordDeriv3R l (coordDeriv3R k (ψ a)) p =
        coordDeriv3R l (fun q => coordDeriv3R k (Δ a) q * (Q q)⁻¹ - Δ a q * coordDeriv3R k Q q * (Q q)⁻¹ ^ 2) p := by
      change fderiv ℝ _ p _ = fderiv ℝ _ p _; rw [(hd1_ψ_eq a k).fderiv_eq]
    rw [heq1]
    have hd_d1Δ : DifferentiableAt ℝ (coordDeriv3R k (Δ a)) p :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        ((hΔ_sm a).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).differentiable (by simp) p
    have hd_d1Q : DifferentiableAt ℝ (coordDeriv3R k Q) p :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        (hQ_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).differentiable (by simp) p
    have hdΔ : DifferentiableAt ℝ (Δ a) p := (hΔ_sm a).differentiable (by simp) p
    have hdQ : DifferentiableAt ℝ Q p := hQ_sm.differentiable (by simp) p
    have hdQinv : DifferentiableAt ℝ (fun q => (Q q)⁻¹) p := hdQ.fun_inv hQ_pos.ne'
    rw [coordDeriv3R_sub l (hd_d1Δ.fun_mul hdQinv) ((hdΔ.fun_mul hd_d1Q).fun_mul (hdQinv.fun_pow 2)),
      coordDeriv3R_mul l hd_d1Δ hdQinv, coordDeriv3R_inv l hdQ hQ_pos.ne',
      coordDeriv3R_mul l (hdΔ.fun_mul hd_d1Q) (hdQinv.fun_pow 2), coordDeriv3R_mul l hdΔ hd_d1Q]
    have hd_inv2 : coordDeriv3R l (fun q => (Q q)⁻¹ ^ 2) p = -2 * coordDeriv3R l Q p * (Q p)⁻¹ ^ 3 := by
      have hsq : (fun q => (Q q)⁻¹ ^ 2) = fun q => (Q q)⁻¹ * (Q q)⁻¹ := funext fun q => sq _
      rw [hsq, coordDeriv3R_mul l hdQinv hdQinv, coordDeriv3R_inv l hdQ hQ_pos.ne']
      field_simp [hQ_pos.ne']; ring
    rw [hd_inv2]
    have hrew : coordDeriv3R l (coordDeriv3R k (Δ a)) p * (Q p)⁻¹ +
          coordDeriv3R k (Δ a) p * -(coordDeriv3R l Q p * (Q p ^ 2)⁻¹) -
        ((coordDeriv3R l (Δ a) p * coordDeriv3R k Q p + Δ a p * coordDeriv3R l (coordDeriv3R k Q) p) * (Q p)⁻¹ ^ 2 +
          Δ a p * coordDeriv3R k Q p * (-2 * coordDeriv3R l Q p * (Q p)⁻¹ ^ 3)) =
        coordDeriv3R l (coordDeriv3R k (Δ a)) p * (Q p)⁻¹
        - coordDeriv3R k (Δ a) p * coordDeriv3R l Q p * (Q p)⁻¹ ^ 2
        - coordDeriv3R l (Δ a) p * coordDeriv3R k Q p * (Q p)⁻¹ ^ 2
        - Δ a p * coordDeriv3R l (coordDeriv3R k Q) p * (Q p)⁻¹ ^ 2
        + 2 * Δ a p * coordDeriv3R k Q p * coordDeriv3R l Q p * (Q p)⁻¹ ^ 3 := by
      field_simp [hQ_pos.ne']; ring
    rw [hrew]
    have hq2 : (Q p)⁻¹ ^ 2 ≤ c₀⁻¹ ^ 2 * r⁻¹ ^ 4 := by
      calc (Q p)⁻¹ ^ 2 ≤ (c₀⁻¹ * r⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_inv 2
        _ = c₀⁻¹ ^ 2 * r⁻¹ ^ 4 := by ring
    have hq3 : (Q p)⁻¹ ^ 3 ≤ c₀⁻¹ ^ 3 * r⁻¹ ^ 6 := by
      calc (Q p)⁻¹ ^ 3 ≤ (c₀⁻¹ * r⁻¹ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hQ_inv 3
        _ = c₀⁻¹ ^ 3 * r⁻¹ ^ 6 := by ring
    have ht1 : |coordDeriv3R l (coordDeriv3R k (Δ a)) p * (Q p)⁻¹| ≤ M₂ * c₀⁻¹ * R_r * r⁻¹ ^ 3 := by
      rw [abs_mul, abs_inv, abs_of_pos hQ_pos]
      calc |coordDeriv3R l (coordDeriv3R k (Δ a)) p| * (Q p)⁻¹ ≤ M₂ * (c₀⁻¹ * r⁻¹ ^ 2) :=
            mul_le_mul (hd2_Δ a k l) hQ_inv (by positivity) hM₂_nn
        _ = M₂ * c₀⁻¹ * r * r⁻¹ ^ 3 := by field_simp [hr_pos.ne']
        _ ≤ M₂ * c₀⁻¹ * R_r * r⁻¹ ^ 3 := by gcongr
    have ht2 : |coordDeriv3R k (Δ a) p * coordDeriv3R l Q p * (Q p)⁻¹ ^ 2| ≤ 6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hQ_pos]
      calc |coordDeriv3R k (Δ a) p| * |coordDeriv3R l Q p| * (Q p)⁻¹ ^ 2
          ≤ (M₁ * (6 * M₁ ^ 2 * r)) * (c₀⁻¹ ^ 2 * r⁻¹ ^ 4) :=
            mul_le_mul (mul_le_mul (hd1_Δ a k) (hd1_Q l) (abs_nonneg _) hM₁_pos.le) hq2 (by positivity) (by positivity)
        _ = 6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by field_simp [hr_pos.ne']
    have ht3 : |coordDeriv3R l (Δ a) p * coordDeriv3R k Q p * (Q p)⁻¹ ^ 2| ≤ 6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hQ_pos]
      calc |coordDeriv3R l (Δ a) p| * |coordDeriv3R k Q p| * (Q p)⁻¹ ^ 2
          ≤ (M₁ * (6 * M₁ ^ 2 * r)) * (c₀⁻¹ ^ 2 * r⁻¹ ^ 4) :=
            mul_le_mul (mul_le_mul (hd1_Δ a l) (hd1_Q k) (abs_nonneg _) hM₁_pos.le) hq2 (by positivity) (by positivity)
        _ = 6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by field_simp [hr_pos.ne']
    have ht4 : |Δ a p * coordDeriv3R l (coordDeriv3R k Q) p * (Q p)⁻¹ ^ 2| ≤ M₁ * C_Q2 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hQ_pos]
      calc |Δ a p| * |coordDeriv3R l (coordDeriv3R k Q) p| * (Q p)⁻¹ ^ 2
          ≤ ((M₁ * r) * C_Q2) * (c₀⁻¹ ^ 2 * r⁻¹ ^ 4) :=
            mul_le_mul (mul_le_mul (hΔ_bd a) (hd2_Q k l) (abs_nonneg _) (by positivity)) hq2 (by positivity) (by positivity)
        _ = M₁ * C_Q2 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 := by field_simp [hr_pos.ne']
    have ht5 : |2 * Δ a p * coordDeriv3R k Q p * coordDeriv3R l Q p * (Q p)⁻¹ ^ 3| ≤
        72 * M₁ ^ 5 * c₀⁻¹ ^ 3 * r⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_inv, abs_of_pos hQ_pos]
      calc 2 * |Δ a p| * |coordDeriv3R k Q p| * |coordDeriv3R l Q p| * (Q p)⁻¹ ^ 3
          ≤ (2 * (M₁ * r) * (6 * M₁ ^ 2 * r) * (6 * M₁ ^ 2 * r)) * (c₀⁻¹ ^ 3 * r⁻¹ ^ 6) := by
            have h12 : 2 * |Δ a p| * |coordDeriv3R k Q p| ≤ 2 * (M₁ * r) * (6 * M₁ ^ 2 * r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hΔ_bd a) (by norm_num)) (hd1_Q k) (abs_nonneg _) (by positivity)
            exact mul_le_mul (mul_le_mul h12 (hd1_Q l) (abs_nonneg _) (by positivity)) hq3 (by positivity) (by positivity)
        _ = 72 * M₁ ^ 5 * c₀⁻¹ ^ 3 * r⁻¹ ^ 3 := by field_simp [hr_pos.ne']; ring
    have htri : ∀ x1 x2 x3 x4 x5 : ℝ, |x1 - x2 - x3 - x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 => by
      calc |x1 - x2 - x3 - x4 + x5| ≤ |x1 - x2 - x3 - x4| + |x5| := abs_add_le _ _
        _ ≤ |x1 - x2 - x3| + |x4| + |x5| := by linarith [abs_sub (x1 - x2 - x3) x4]
        _ ≤ |x1 - x2| + |x3| + |x4| + |x5| := by linarith [abs_sub (x1 - x2) x3]
        _ ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by linarith [abs_sub x1 x2]
    refine (htri _ _ _ _ _).trans ?_
    have hsum : M₂ * c₀⁻¹ * R_r * r⁻¹ ^ 3 + 6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 +
        6 * M₁ ^ 3 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 + M₁ * C_Q2 * c₀⁻¹ ^ 2 * r⁻¹ ^ 3 +
        72 * M₁ ^ 5 * c₀⁻¹ ^ 3 * r⁻¹ ^ 3 = K₂ * r⁻¹ ^ 3 := by dsimp only [K₂]; ring
    linarith [ht1, ht2, ht3, ht4, ht5, hsum]

/-- Uniform `O(1), O(r⁻¹), O(r⁻²)` bounds on the cut-off amplitude `h_out = χ_out * h₀` and its
1st and 2nd coordinate partial derivatives at `p`. -/
lemma cutoff_hout_deriv_bounds {T₁ T₂ H₀ H₁ H₂ R_r ρ : ℝ}
    (hT₁_nn : 0 ≤ T₁) (hT₂_nn : 0 ≤ T₂) (hH₁_nn : 0 ≤ H₁) (hH₂_nn : 0 ≤ H₂) (hρ_pos : 0 < ρ)
    (hT₁_bd : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ T₁)
    (hT₂_bd : ∀ s : ℝ, |deriv (deriv Real.smoothTransition) s| ≤ T₂)
    {h0 : (Fin 3 → ℝ) → ℂ} (hh0_sm : ContDiff ℝ (⊤ : ℕ∞) h0)
    (hH₀_bd : ∀ q, ‖h0 q‖ ≤ H₀)
    (hH₁_bd : ∀ k q, ‖coordDeriv3 k h0 q‖ ≤ H₁)
    (hH₂_bd : ∀ k l q, ‖coordDeriv3 l (coordDeriv3 k h0) q‖ ≤ H₂)
    {p₀ p : Fin 3 → ℝ}
    (hr_pos : 0 < Real.sqrt (euc3Sq (p - p₀)))
    (hr_le_Rr : Real.sqrt (euc3Sq (p - p₀)) ≤ R_r) :
    let r : ℝ := Real.sqrt (euc3Sq (p - p₀))
    let χ_out : (Fin 3 → ℝ) → ℝ := fun q => 1 - Real.smoothTransition (2 - euc3Sq (q - p₀) / ρ ^ 2)
    let h_out : (Fin 3 → ℝ) → ℂ := fun q => ((χ_out q : ℝ) : ℂ) * h0 q
    let L₁ : ℝ := 4 * T₁ * H₀ + R_r * H₁
    let L₂ : ℝ := (16 * T₂ + 4 * T₁) * H₀ + 8 * T₁ * R_r * H₁ + R_r ^ 2 * H₂
    ‖h_out p‖ ≤ H₀ ∧
    (∀ k : Fin 3, ‖coordDeriv3 k h_out p‖ ≤ L₁ * r⁻¹) ∧
    (∀ k l : Fin 3, ‖coordDeriv3 l (coordDeriv3 k h_out) p‖ ≤ L₂ * r⁻¹ ^ 2) := by
  intro r χ_out h_out L₁ L₂
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  let sfun : (Fin 3 → ℝ) → ℝ := fun q => 2 - euc3Sq (q - p₀) / ρ ^ 2
  have hsfun_sm : ContDiff ℝ (⊤ : ℕ∞) sfun :=
    contDiff_const.sub ((contDiff_euc3Sq.comp (contDiff_id.sub contDiff_const)).div_const _)
  have hχ_in_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q => Real.smoothTransition (sfun q)) := hT_sm.comp hsfun_sm
  have hχ_out_sm : ContDiff ℝ (⊤ : ℕ∞) χ_out := contDiff_const.sub hχ_in_sm
  have hr_sq : r ^ 2 = euc3Sq (p - p₀) := Real.sq_sqrt (euc3Sq_nonneg _)
  have hχ_bd : |χ_out p| ≤ 1 := by
    dsimp only [χ_out]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg (2 - euc3Sq (p - p₀) / ρ ^ 2)]
  have hd1_sfun (k : Fin 3) (q : Fin 3 → ℝ) : coordDeriv3R k sfun q = -(2 * (q k - p₀ k) / ρ ^ 2) := by
    have h1 : sfun = fun y => 2 - (ρ ^ 2)⁻¹ * euc3Sq (y - p₀) := funext fun y => by simp [sfun, div_eq_inv_mul]
    have heuc_d : DifferentiableAt ℝ (fun y => euc3Sq (y - p₀)) q :=
      (contDiff_euc3Sq.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) q
    rw [h1, coordDeriv3R_sub k (differentiableAt_const (c := (2 : ℝ))) ((differentiableAt_const (c := (ρ ^ 2)⁻¹)).fun_mul heuc_d),
      coordDeriv3R_mul k (differentiableAt_const (c := (ρ ^ 2)⁻¹)) heuc_d,
      coordDeriv3R_euc3Sq_sub k p₀ q]
    have hc0 (c : ℝ) : coordDeriv3R k (fun _ => c) q = 0 := by change fderiv ℝ (fun _ => c) q _ = 0; simp
    rw [hc0 2, hc0 ((ρ ^ 2)⁻¹)]; ring
  have hd1_χ_eq (k : Fin 3) (q : Fin 3 → ℝ) :
      coordDeriv3R k χ_out q = deriv Real.smoothTransition (sfun q) * (2 * (q k - p₀ k) / ρ ^ 2) := by
    have hc0 : coordDeriv3R k (fun _ => (1 : ℝ)) q = 0 := by change fderiv ℝ (fun _ => (1 : ℝ)) q _ = 0; simp
    dsimp only [χ_out]
    rw [coordDeriv3R_sub k (differentiableAt_const (c := (1 : ℝ))) (hχ_in_sm.differentiable (by simp) q), hc0, zero_sub]
    change -(coordDeriv3R k (fun y => Real.smoothTransition (sfun y)) q) = _
    rw [coordDeriv3R_comp_real k (hT_sm.differentiable (by simp) _) (hsfun_sm.differentiable (by simp) q),
      hd1_sfun k q]; ring
  have hd1_χ (k : Fin 3) : |coordDeriv3R k χ_out p| ≤ 4 * T₁ * r⁻¹ := by
    rw [hd1_χ_eq k p]
    by_cases hlt : 2 * ρ ^ 2 < euc3Sq (p - p₀)
    · have hs_neg : sfun p < 0 := by dsimp only [sfun]; rw [sub_neg, lt_div_iff₀ (sq_pos_of_pos hρ_pos)]; exact hlt
      have h0 : deriv Real.smoothTransition (sfun p) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 (sfun p)] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu => Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev.deriv_eq]; simp
      rw [h0, zero_mul, abs_zero]; positivity
    · push Not at hlt
      have hinv_ρ : (ρ ^ 2)⁻¹ ≤ 2 * r⁻¹ ^ 2 := by
        have h1 : r ^ 2 ≤ 2 * ρ ^ 2 := by rw [hr_sq]; exact hlt
        calc (ρ ^ 2)⁻¹ = 2 * (2 * ρ ^ 2)⁻¹ := by field_simp [hρ_pos.ne']
          _ ≤ 2 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hr_pos) h1) (by norm_num)
          _ = 2 * r⁻¹ ^ 2 := by rw [inv_pow]
      have hpk : |p k - p₀ k| ≤ r := by
        have h1 : |p k - p₀ k| ≤ ‖p - p₀‖ := by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - p₀) k
        exact h1.trans (Real.le_sqrt_of_sq_le (norm_sq_le_euc3Sq _))
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc |deriv Real.smoothTransition (sfun p)| * (2 * |p k - p₀ k| / ρ ^ 2)
          ≤ T₁ * (2 * r * (2 * r⁻¹ ^ 2)) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul (hT₁_bd _) (mul_le_mul (mul_le_mul_of_nonneg_left hpk (by norm_num)) hinv_ρ (by positivity) (by positivity))
              (by positivity) hT₁_nn
        _ = 4 * T₁ * r⁻¹ := by field_simp [hr_pos.ne']; ring
  have hd2_χ (k l : Fin 3) : |coordDeriv3R l (coordDeriv3R k χ_out) p| ≤ (16 * T₂ + 4 * T₁) * r⁻¹ ^ 2 := by
    have hfn : coordDeriv3R k χ_out = fun q => deriv Real.smoothTransition (sfun q) * (2 * (q k - p₀ k) / ρ ^ 2) :=
      funext (hd1_χ_eq k)
    have hTd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := by
      have heq : deriv Real.smoothTransition = fun s => fderiv ℝ Real.smoothTransition s 1 := funext fun s => by
        rw [(hT_sm.differentiable (by simp) s).hasDerivAt.hasFDerivAt.fderiv]; simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hT_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hlin : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => 2 * (q k - p₀ k) / ρ ^ 2) p := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ => 2 * (q k - p₀ k) / ρ ^ 2) :=
        (contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.sub
          contDiff_const)).div_const (ρ ^ 2)
      exact hcd.differentiable (by simp) p
    have hlin_d : coordDeriv3R l (fun q : Fin 3 → ℝ => 2 * (q k - p₀ k) / ρ ^ 2) p =
        (if k = l then 2 / ρ ^ 2 else 0) := by
      have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => 2 * (q k - p₀ k) / ρ ^ 2)
          ((2 / ρ ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) p := by
        have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.fun_sub (hasFDerivAt_const (p₀ k) p)
        have hm1 : HasFDerivAt (fun q : Fin 3 → ℝ => (2 / ρ ^ 2) * (q k - p₀ k))
            ((2 / ρ ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) p := by
          simpa using hc.const_mul (2 / ρ ^ 2)
        have hfeq : (fun q : Fin 3 → ℝ => (2 / ρ ^ 2) * (q k - p₀ k)) = fun q => 2 * (q k - p₀ k) / ρ ^ 2 :=
          funext fun q => by ring
        rwa [hfeq] at hm1
      change fderiv ℝ _ p _ = _
      rw [h1.fderiv]; simp [Pi.single_apply]
    have hTcomp : DifferentiableAt ℝ (fun q => deriv Real.smoothTransition (sfun q)) p :=
      (hTd1.comp hsfun_sm).differentiable (by simp) p
    rw [hfn, coordDeriv3R_mul l hTcomp hlin,
      coordDeriv3R_comp_real l (hTd1.differentiable (by simp) _) (hsfun_sm.differentiable (by simp) p),
      hd1_sfun l p, hlin_d]
    by_cases hlt : 2 * ρ ^ 2 < euc3Sq (p - p₀)
    · have hs_neg : sfun p < 0 := by dsimp only [sfun]; rw [sub_neg, lt_div_iff₀ (sq_pos_of_pos hρ_pos)]; exact hlt
      have h01 : deriv Real.smoothTransition (sfun p) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 (sfun p)] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu => Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev.deriv_eq]; simp
      have h02 : deriv (deriv Real.smoothTransition) (sfun p) = 0 := by
        have hev : deriv Real.smoothTransition =ᶠ[𝓝 (sfun p)] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu => by
            have h1 : Real.smoothTransition =ᶠ[𝓝 u] 0 :=
              Filter.eventually_of_mem (Iio_mem_nhds hu) fun w hw => Real.smoothTransition.zero_of_nonpos hw.le
            rw [h1.deriv_eq]; simp
        rw [hev.deriv_eq]; simp
      rw [h01, h02]; simp; positivity
    · push Not at hlt
      have hinv_ρ : (ρ ^ 2)⁻¹ ≤ 2 * r⁻¹ ^ 2 := by
        have h1 : r ^ 2 ≤ 2 * ρ ^ 2 := by rw [hr_sq]; exact hlt
        calc (ρ ^ 2)⁻¹ = 2 * (2 * ρ ^ 2)⁻¹ := by field_simp [hρ_pos.ne']
          _ ≤ 2 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hr_pos) h1) (by norm_num)
          _ = 2 * r⁻¹ ^ 2 := by rw [inv_pow]
      have hpk (a : Fin 3) : |p a - p₀ a| ≤ r :=
        (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - p₀) a : |p a - p₀ a| ≤ ‖p - p₀‖).trans
          (Real.le_sqrt_of_sq_le (norm_sq_le_euc3Sq _))
      refine (abs_add_le _ _).trans ?_
      have ht1 : |deriv (deriv Real.smoothTransition) (sfun p) * -(2 * (p l - p₀ l) / ρ ^ 2) * (2 * (p k - p₀ k) / ρ ^ 2)| ≤
          16 * T₂ * r⁻¹ ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (sq_pos_of_pos hρ_pos), div_eq_mul_inv, div_eq_mul_inv]
        calc |deriv (deriv Real.smoothTransition) (sfun p)| * (2 * |p l - p₀ l| * (ρ ^ 2)⁻¹) * (2 * |p k - p₀ k| * (ρ ^ 2)⁻¹)
            ≤ T₂ * (2 * r * (2 * r⁻¹ ^ 2)) * (2 * r * (2 * r⁻¹ ^ 2)) := by
              have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hpk l) (by norm_num : (0 : ℝ) ≤ 2)) hinv_ρ (by positivity) (by positivity)
              have hb := mul_le_mul (mul_le_mul_of_nonneg_left (hpk k) (by norm_num : (0 : ℝ) ≤ 2)) hinv_ρ (by positivity) (by positivity)
              exact mul_le_mul (mul_le_mul (hT₂_bd _) ha (by positivity) hT₂_nn) hb (by positivity) (by positivity)
          _ = 16 * T₂ * r⁻¹ ^ 2 := by field_simp [hr_pos.ne']; ring
      have ht2 : |deriv Real.smoothTransition (sfun p) * (if k = l then 2 / ρ ^ 2 else 0)| ≤ 4 * T₁ * r⁻¹ ^ 2 := by
        rw [abs_mul]
        have hif : |if k = l then 2 / ρ ^ 2 else 0| ≤ 4 * r⁻¹ ^ 2 := by
          split_ifs
          · rw [abs_of_pos (by positivity), div_eq_mul_inv]; linarith
          · simp; positivity
        calc |deriv Real.smoothTransition (sfun p)| * |if k = l then 2 / ρ ^ 2 else 0|
            ≤ T₁ * (4 * r⁻¹ ^ 2) := mul_le_mul (hT₁_bd _) hif (abs_nonneg _) hT₁_nn
          _ = 4 * T₁ * r⁻¹ ^ 2 := by ring
      linarith
  have h1r : (1 : ℝ) ≤ R_r * r⁻¹ := (le_mul_inv_iff₀ hr_pos).mpr (by linarith)
  have h1r2 : (1 : ℝ) ≤ R_r ^ 2 * r⁻¹ ^ 2 := by
    have := pow_le_pow_left₀ zero_le_one h1r 2; rwa [one_pow, mul_pow] at this
  have hχC_diff (q : Fin 3 → ℝ) : DifferentiableAt ℝ (fun y => ((χ_out y : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q (hχ_out_sm.differentiable (by simp) q)
  refine ⟨?_, fun k => ?_, fun k l => ?_⟩
  · dsimp only [h_out]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ_bd).trans (hH₀_bd p)
  · dsimp only [h_out]
    rw [coordDeriv3_mul k (hχC_diff p) (hh0_sm.differentiable (by simp) p),
      coordDeriv3_ofReal k (hχ_out_sm.differentiable (by simp) p)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |coordDeriv3R k χ_out p| * ‖h0 p‖ ≤ 4 * T₁ * H₀ * r⁻¹ := by
      calc |coordDeriv3R k χ_out p| * ‖h0 p‖ ≤ (4 * T₁ * r⁻¹) * H₀ :=
            mul_le_mul (hd1_χ k) (hH₀_bd p) (norm_nonneg _) (by positivity)
        _ = 4 * T₁ * H₀ * r⁻¹ := by ring
    have h2 : |χ_out p| * ‖coordDeriv3 k h0 p‖ ≤ R_r * H₁ * r⁻¹ := by
      calc |χ_out p| * ‖coordDeriv3 k h0 p‖ ≤ 1 * H₁ :=
            mul_le_mul hχ_bd (hH₁_bd k p) (norm_nonneg _) zero_le_one
        _ ≤ (R_r * r⁻¹) * H₁ := by nlinarith [hH₁_nn]
        _ = R_r * H₁ * r⁻¹ := by ring
    dsimp only [L₁]; linarith
  · have hfn : coordDeriv3 k h_out = fun q =>
        ((coordDeriv3R k χ_out q : ℝ) : ℂ) * h0 q + ((χ_out q : ℝ) : ℂ) * coordDeriv3 k h0 q := funext fun q => by
      dsimp only [h_out]
      rw [coordDeriv3_mul k (hχC_diff q) (hh0_sm.differentiable (by simp) q),
        coordDeriv3_ofReal k (hχ_out_sm.differentiable (by simp) q)]
    have hd_d1χ : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3R k χ_out) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        (hχ_out_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hdA : DifferentiableAt ℝ (fun q => ((coordDeriv3R k χ_out q : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.differentiableAt.comp p (hd_d1χ.differentiable (by simp) p)
    have hdB : DifferentiableAt ℝ h0 p := hh0_sm.differentiable (by simp) p
    have hdC : DifferentiableAt ℝ (fun q => ((χ_out q : ℝ) : ℂ)) p := hχC_diff p
    have hdD : DifferentiableAt ℝ (coordDeriv3 k h0) p := (contDiff_coordDeriv3 hh0_sm k).differentiable (by simp) p
    have hadd : coordDeriv3 l (coordDeriv3 k h_out) p =
        coordDeriv3 l (fun q => ((coordDeriv3R k χ_out q : ℝ) : ℂ) * h0 q) p +
        coordDeriv3 l (fun q => ((χ_out q : ℝ) : ℂ) * coordDeriv3 k h0 q) p := by
      rw [hfn]; change fderiv ℝ _ p _ = _
      rw [((hdA.fun_mul hdB).hasFDerivAt.fun_add (hdC.fun_mul hdD).hasFDerivAt).fderiv]; simp [coordDeriv3]
    rw [hadd, coordDeriv3_mul l hdA hdB, coordDeriv3_mul l hdC hdD,
      coordDeriv3_ofReal l (hd_d1χ.differentiable (by simp) p),
      coordDeriv3_ofReal l (hχ_out_sm.differentiable (by simp) p)]
    have ha : ‖((coordDeriv3R l (coordDeriv3R k χ_out) p : ℝ) : ℂ) * h0 p‖ ≤ (16 * T₂ + 4 * T₁) * H₀ * r⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ((16 * T₂ + 4 * T₁) * r⁻¹ ^ 2) * H₀ := mul_le_mul (hd2_χ k l) (hH₀_bd p) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hb : ‖((coordDeriv3R k χ_out p : ℝ) : ℂ) * coordDeriv3 l h0 p‖ ≤ 4 * T₁ * R_r * H₁ * r⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |coordDeriv3R k χ_out p| * ‖coordDeriv3 l h0 p‖ ≤ (4 * T₁ * r⁻¹) * H₁ :=
            mul_le_mul (hd1_χ k) (hH₁_bd l p) (norm_nonneg _) (by positivity)
        _ ≤ (4 * T₁ * r⁻¹) * (H₁ * (R_r * r⁻¹)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hH₁_nn h1r) (by positivity)
        _ = 4 * T₁ * R_r * H₁ * r⁻¹ ^ 2 := by ring
    have hc : ‖((coordDeriv3R l χ_out p : ℝ) : ℂ) * coordDeriv3 k h0 p‖ ≤ 4 * T₁ * R_r * H₁ * r⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |coordDeriv3R l χ_out p| * ‖coordDeriv3 k h0 p‖ ≤ (4 * T₁ * r⁻¹) * H₁ :=
            mul_le_mul (hd1_χ l) (hH₁_bd k p) (norm_nonneg _) (by positivity)
        _ ≤ (4 * T₁ * r⁻¹) * (H₁ * (R_r * r⁻¹)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hH₁_nn h1r) (by positivity)
        _ = 4 * T₁ * R_r * H₁ * r⁻¹ ^ 2 := by ring
    have hd' : ‖((χ_out p : ℝ) : ℂ) * coordDeriv3 l (coordDeriv3 k h0) p‖ ≤ R_r ^ 2 * H₂ * r⁻¹ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |χ_out p| * ‖coordDeriv3 l (coordDeriv3 k h0) p‖ ≤ 1 * H₂ :=
            mul_le_mul hχ_bd (hH₂_bd k l p) (norm_nonneg _) zero_le_one
        _ ≤ (R_r ^ 2 * r⁻¹ ^ 2) * H₂ := by nlinarith [hH₂_nn]
        _ = R_r ^ 2 * H₂ * r⁻¹ ^ 2 := by ring
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    dsimp only [L₂]; linarith [ha, hb, hc, hd']

/-- Uniform bounds on the 1st and 2nd derivatives of `Real.smoothTransition` on `ℝ`. -/
lemma exists_smoothTransition_deriv_bounds :
    ∃ T₁ T₂ : ℝ, 0 ≤ T₁ ∧ 0 ≤ T₂ ∧
      (∀ s : ℝ, |deriv Real.smoothTransition s| ≤ T₁) ∧
      (∀ s : ℝ, |deriv (deriv Real.smoothTransition) s| ≤ T₂) := by
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    (hT_sm.continuous_deriv (by simp)).abs.continuousOn
  have hTd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := by
    have heq : deriv Real.smoothTransition = fun s => fderiv ℝ Real.smoothTransition s 1 := funext fun s => by
      rw [(hT_sm.differentiable (by simp) s).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hT_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    ((hTd1.continuous_deriv (by simp)).abs.continuousOn)
  refine ⟨|deriv Real.smoothTransition s₁|, |deriv (deriv Real.smoothTransition) s₂|,
    abs_nonneg _, abs_nonneg _, fun s => ?_, fun s => ?_⟩
  · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact hs₁ hs
    · have h0 : deriv Real.smoothTransition s = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu => Real.smoothTransition.zero_of_nonpos hu.le
          rw [hev.deriv_eq]; simp
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu => Real.smoothTransition.one_of_one_le hu.le
          rw [hev.deriv_eq]; simp
      rw [h0, abs_zero]; exact abs_nonneg _
  · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact hs₂ hs
    · have h0 : deriv (deriv Real.smoothTransition) s = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hlt | hgt
        · have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu => by
              have h1 : Real.smoothTransition =ᶠ[𝓝 u] 0 :=
                Filter.eventually_of_mem (Iio_mem_nhds hu) fun w hw => Real.smoothTransition.zero_of_nonpos hw.le
              rw [h1.deriv_eq]; simp
          rw [hev.deriv_eq]; simp
        · have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] 0 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu => by
              have h1 : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
                Filter.eventually_of_mem (Ioi_mem_nhds hu) fun w hw => Real.smoothTransition.one_of_one_le hw.le
              rw [h1.deriv_eq]; simp
          rw [hev.deriv_eq]; simp
      rw [h0, abs_zero]; exact abs_nonneg _

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
