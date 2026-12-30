/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenImages

/-!
# Taylor Consistency and Lipschitz Bounds for Rotated-Square Harmonic Corrections

Proves `O(δ²)` discrete massive Laplacian consistency (`abs_discMassLap_freeGreenR2_le`,
`abs_discMassLap_rotSquareHarmonicCorr_le`) and explicit Lipschitz continuity
(`lipschitz_freeGreenR2`, `lipschitz_rotSquareHarmonicCorr`) for rotated-square harmonic
corrections `H_Ω(·, y)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Elementary 4th-Order MVT Taylor Remainder -/

private lemma mvt_bound_zero {g g' : ℝ → ℝ} {δ M : ℝ} (_hδ : 0 ≤ δ) (hg0 : g 0 = 0)
    (hd : ∀ s ∈ Set.Icc 0 δ, HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ Set.Icc 0 δ, |g' s| ≤ M) :
    ∀ s ∈ Set.Icc 0 δ, |g s| ≤ M * s := fun s hs => by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [hg0]
  · have hc : ContinuousOn g (Set.Icc 0 s) := fun x hx => (hd x ⟨hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope g g' hs0 hc fun x hx => hd x ⟨hx.1.le, hx.2.le.trans hs.2⟩
    rw [hg0, sub_zero, sub_zero, eq_div_iff hs0.ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_right (hb c ⟨hcI.1.le, hcI.2.le.trans hs.2⟩) hs0.le

private lemma second_diff_sub_deriv2_le {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {u δ M : ℝ} (hδ : 0 < δ)
    (h1 : ∀ s, HasDerivAt f (f₁ s) s) (h2 : ∀ s, HasDerivAt f₁ (f₂ s) s)
    (h3 : ∀ s, HasDerivAt f₂ (f₃ s) s) (h4 : ∀ s, HasDerivAt f₃ (f₄ s) s)
    (hM : ∀ s ∈ Set.Icc (u - δ) (u + δ), |f₄ s| ≤ M) :
    |δ⁻¹ ^ 2 * (f (u + δ) + f (u - δ) - 2 * f u) - f₂ u| ≤ 2 * M * δ ^ 2 := by
  let h₀ : ℝ → ℝ := fun s => f (u + s) + f (u - s) - 2 * f u - s ^ 2 * f₂ u
  let h₁ : ℝ → ℝ := fun s => f₁ (u + s) - f₁ (u - s) - 2 * s * f₂ u
  let h₂ : ℝ → ℝ := fun s => f₂ (u + s) + f₂ (u - s) - 2 * f₂ u
  let h₃ : ℝ → ℝ := fun s => f₃ (u + s) - f₃ (u - s)
  let h₄ : ℝ → ℝ := fun s => f₄ (u + s) + f₄ (u - s)
  have hadd : ∀ s, HasDerivAt (fun x => u + x) 1 s := fun s => by simpa using (hasDerivAt_id s).const_add u
  have hsub : ∀ s, HasDerivAt (fun x => u - x) (-1) s := fun s => by simpa using (hasDerivAt_id s).const_sub u
  have hd0 : ∀ s, HasDerivAt h₀ (h₁ s) s := fun s =>
    ((((h1 (u + s)).comp s (hadd s)).add ((h1 (u - s)).comp s (hsub s))).sub_const (2 * f u) |>.sub
      ((hasDerivAt_pow 2 s).mul_const (f₂ u))).congr_deriv (by dsimp [h₁]; ring)
  have hd1 : ∀ s, HasDerivAt h₁ (h₂ s) s := fun s =>
    ((((h2 (u + s)).comp s (hadd s)).sub ((h2 (u - s)).comp s (hsub s))).sub
      (((hasDerivAt_id s).const_mul 2).mul_const (f₂ u))).congr_deriv (by dsimp [h₂]; ring)
  have hd2 : ∀ s, HasDerivAt h₂ (h₃ s) s := fun s =>
    ((((h3 (u + s)).comp s (hadd s)).add ((h3 (u - s)).comp s (hsub s))).sub_const (2 * f₂ u)).congr_deriv (by dsimp [h₃]; ring)
  have hd3 : ∀ s, HasDerivAt h₃ (h₄ s) s := fun s =>
    (((h4 (u + s)).comp s (hadd s)).sub ((h4 (u - s)).comp s (hsub s))).congr_deriv (by dsimp [h₄]; ring)
  have hb4 : ∀ s ∈ Set.Icc 0 δ, |h₄ s| ≤ 2 * M := fun s hs => by
    dsimp [h₄]; exact (abs_add_le _ _).trans (by linarith [hM (u + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, hM (u - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩])
  have hb3 : ∀ s ∈ Set.Icc 0 δ, |h₃ s| ≤ 2 * M * δ := fun s hs =>
    (mvt_bound_zero hδ.le (by simp [h₃]) (fun x _ => hd3 x) hb4 s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by have := (abs_nonneg (h₄ 0)).trans (hb4 0 ⟨le_rfl, hδ.le⟩); linarith))
  have hb2 : ∀ s ∈ Set.Icc 0 δ, |h₂ s| ≤ 2 * M * δ ^ 2 := fun s hs =>
    (mvt_bound_zero hδ.le (by simp [h₂]; ring) (fun x _ => hd2 x) hb3 s hs).trans (by rw [sq]; nlinarith [hs.2, (abs_nonneg (h₃ 0)).trans (hb3 0 ⟨le_rfl, hδ.le⟩)])
  have hb1 : ∀ s ∈ Set.Icc 0 δ, |h₁ s| ≤ 2 * M * δ ^ 3 := fun s hs =>
    (mvt_bound_zero hδ.le (by simp [h₁]) (fun x _ => hd1 x) hb2 s hs).trans (by rw [pow_succ]; nlinarith [hs.2, (abs_nonneg (h₂ 0)).trans (hb2 0 ⟨le_rfl, hδ.le⟩)])
  have hb0 := mvt_bound_zero hδ.le (by simp [h₀]; ring) (fun x _ => hd0 x) hb1 δ ⟨hδ.le, le_rfl⟩
  have heq : δ⁻¹ ^ 2 * (f (u + δ) + f (u - δ) - 2 * f u) - f₂ u = δ⁻¹ ^ 2 * h₀ δ := by dsimp [h₀]; field_simp [hδ.ne']
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ⁻¹ ^ 2)]
  exact (mul_le_mul_of_nonneg_left hb0 (by positivity)).trans_eq (by field_simp [hδ.ne'])

/-! ### 2. `O(δ²)` Discrete Massive Laplacian Consistency of `freeGreenR2` and `rotSquareHarmonicCorr` -/

/-- Exact `O(δ²)` discrete massive Laplacian bound for `freeGreenR2 m (δ • w - p)` away from `p`. -/
theorem abs_discMassLap_freeGreenR2_le {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 4)
    (p : ℝ × ℝ) (z : ℤ × ℤ) (hdist : r ≤ euclidNorm2D ((latticeScale δ z).1 - p.1, (latticeScale δ z).2 - p.2)) :
    |discMassLap δ m (fun w => freeGreenR2 m ((latticeScale δ w).1 - p.1, (latticeScale δ w).2 - p.2)) z| ≤
      (40000000 / (Real.pi * m ^ 2 * r ^ 6)) * δ ^ 2 *
        Real.exp (-m * euclidNorm2D ((latticeScale δ z).1 - p.1, (latticeScale δ z).2 - p.2) / 4) := by
  let x := (latticeScale δ z).1 - p.1; let y := (latticeScale δ z).2 - p.2
  let d := euclidNorm2D (x, y); have hd : 0 < d := lt_of_lt_of_le hr hdist
  let K : ℝ → ℝ × ℝ → ℝ := fun t w => (4 * Real.pi * t)⁻¹ * Real.exp (-((w.1 ^ 2 + w.2 ^ 2) / (4 * t)))
  have hfgK : ∀ w : ℝ × ℝ, freeGreenR2 m w = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * K t w := fun w => by
    rw [freeGreenR2_eq_radial]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by dsimp [K]; ring
  have hneigh : ∀ e ∈ nnDirs, r / 2 ≤ euclidNorm2D ((latticeScale δ (z + e)).1 - p.1, (latticeScale δ (z + e)).2 - p.2) := fun e he => by
    have he1 : euclidNorm2D (δ * (e.1 : ℝ), δ * (e.2 : ℝ)) = δ := by
      rcases e with ⟨e1, e2⟩
      simp only [nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [euclidNorm2D, Real.sqrt_sq hδ.le]
    have htri := euclidNorm2D_add_le ((latticeScale δ (z + e)).1 - p.1, (latticeScale δ (z + e)).2 - p.2) (-(δ * (e.1 : ℝ)), -(δ * (e.2 : ℝ)))
    have hsum : (((latticeScale δ (z + e)).1 - p.1) + -(δ * (e.1 : ℝ)), ((latticeScale δ (z + e)).2 - p.2) + -(δ * (e.2 : ℝ))) = (x, y) := by
      ext <;> simp [x, y, latticeScale, mul_add] <;> ring
    have hneg : euclidNorm2D (-(δ * (e.1 : ℝ)), -(δ * (e.2 : ℝ))) = δ :=
      (show euclidNorm2D (-(δ * (e.1 : ℝ)), -(δ * (e.2 : ℝ))) = euclidNorm2D (δ * (e.1 : ℝ), δ * (e.2 : ℝ)) by
        unfold euclidNorm2D; congr 1; ring).trans he1
    rw [hsum, hneg] at htri; linarith
  have hgreen_int : ∀ w : ℝ × ℝ, r / 2 ≤ euclidNorm2D w →
      IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * K t w) (Set.Ioi 0) volume := fun w hw => by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul (Real.pi * (r / 2) ^ 2)⁻¹).mono'
      (by dsimp [K]; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [K]; positivity), mul_comm (Real.exp _)]
    have hsq : (r / 2) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by rw [← euclidNorm2D_sq w]; exact sq_le_sq' (by linarith [euclidNorm2D_nonneg w]) hw
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))) (by positivity)).trans (radial_heat_le_inv_sq (half_pos hr) ht0)) (Real.exp_pos _).le
  let Kt : ℝ → ℝ := fun t => ((x ^ 2 + y ^ 2) / (4 * t ^ 2) - t⁻¹) * K t (x, y)
  have hKt_deriv : ∀ t > 0, HasDerivAt (fun s => Real.exp (-(m ^ 2) * s) * K s (x, y))
      (Real.exp (-(m ^ 2) * t) * (Kt t - m ^ 2 * K t (x, y))) t := fun t ht => by
    have hd_exp : HasDerivAt (fun s => Real.exp (-(m ^ 2) * s)) (-(m ^ 2) * Real.exp (-(m ^ 2) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(m ^ 2))).exp
    have hd_inv : HasDerivAt (fun s => (4 * Real.pi * s)⁻¹) (-(4 * Real.pi * t ^ 2)⁻¹) t :=
      (((hasDerivAt_id t).const_mul (4 * Real.pi)).inv (by positivity : 4 * Real.pi * t ≠ 0)).congr_deriv
        (by simp only [id_eq]; field_simp [Real.pi_ne_zero, ht.ne'])
    have hd_g : HasDerivAt (fun s => Real.exp (-((x ^ 2 + y ^ 2) / (4 * s))))
        (((x ^ 2 + y ^ 2) / (4 * t ^ 2)) * Real.exp (-((x ^ 2 + y ^ 2) / (4 * t)))) t := by
      have h1 : HasDerivAt (fun s => -((x ^ 2 + y ^ 2) / (4 * s))) ((x ^ 2 + y ^ 2) / (4 * t ^ 2)) t :=
        ((((hasDerivAt_id t).const_mul 4).inv (by positivity : 4 * t ≠ 0)).const_mul (x ^ 2 + y ^ 2)).neg.congr_deriv
          (by simp only [id_eq]; field_simp [ht.ne'])
      simpa [mul_comm] using h1.exp
    exact (hd_exp.mul (hd_inv.mul hd_g)).congr_deriv (by dsimp [K, Kt]; field_simp [Real.pi_ne_zero, ht.ne']; ring)
  have hKt_int : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * Kt t) (Set.Ioi 0) volume := by
    let B := 32 / (Real.pi * r ^ 4)
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul B).mono'
      (by dsimp [Kt, K]; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hd_sq : d ^ 2 = x ^ 2 + y ^ 2 := euclidNorm2D_sq (x, y)
    have h4 : r ^ 4 ≤ d ^ 4 := by nlinarith [sq_le_sq' (by linarith : -d ≤ r) hdist]
    let W := d ^ 2 / (4 * t)
    have hW2 : W ^ 2 / 2 ≤ Real.exp W := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp W (by positivity) 2
    have hW3 : W ^ 3 / 6 ≤ Real.exp W := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp W (by positivity) 3
    have hbd1 : (d ^ 2 / (4 * t ^ 2)) * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) ≤ 24 / (Real.pi * r ^ 4) := by
      rw [Real.exp_neg]
      have h1 : W ^ 3 * (Real.exp W)⁻¹ ≤ 6 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hid : (d ^ 2 / (4 * t ^ 2)) * (4 * Real.pi * t)⁻¹ = (4 / (Real.pi * d ^ 4)) * W ^ 3 := by dsimp [W]; field_simp [Real.pi_ne_zero, ht0.ne', hd.ne']
      calc (d ^ 2 / (4 * t ^ 2)) * ((4 * Real.pi * t)⁻¹ * (Real.exp W)⁻¹) = (4 / (Real.pi * d ^ 4)) * (W ^ 3 * (Real.exp W)⁻¹) := by rw [← mul_assoc, hid]; ring
        _ ≤ (4 / (Real.pi * d ^ 4)) * 6 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (4 / (Real.pi * r ^ 4)) * 6 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le)) (by norm_num)
        _ = 24 / (Real.pi * r ^ 4) := by ring
    have hbd2 : t⁻¹ * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) ≤ 8 / (Real.pi * r ^ 4) := by
      rw [Real.exp_neg]
      have h2 : W ^ 2 * (Real.exp W)⁻¹ ≤ 2 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hid : t⁻¹ * (4 * Real.pi * t)⁻¹ = (4 / (Real.pi * d ^ 4)) * W ^ 2 := by dsimp [W]; field_simp [Real.pi_ne_zero, ht0.ne', hd.ne']
      calc t⁻¹ * ((4 * Real.pi * t)⁻¹ * (Real.exp W)⁻¹) = (4 / (Real.pi * d ^ 4)) * (W ^ 2 * (Real.exp W)⁻¹) := by rw [← mul_assoc, hid]; ring
        _ ≤ (4 / (Real.pi * d ^ 4)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (4 / (Real.pi * r ^ 4)) * 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le)) (by norm_num)
        _ = 8 / (Real.pi * r ^ 4) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    dsimp only [Kt, K]; rw [← hd_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * t)⁻¹ * Real.exp (-(d ^ 2 / (4 * t))))]
    have htri := abs_sub (d ^ 2 / (4 * t ^ 2)) t⁻¹
    rw [abs_of_pos (by positivity : 0 < d ^ 2 / (4 * t ^ 2)), abs_of_pos (inv_pos.mpr ht0)] at htri
    calc |d ^ 2 / (4 * t ^ 2) - t⁻¹| * ((4 * Real.pi * t)⁻¹ * Real.exp (-W))
        ≤ (d ^ 2 / (4 * t ^ 2) + t⁻¹) * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) := mul_le_mul_of_nonneg_right htri (by positivity)
      _ = (d ^ 2 / (4 * t ^ 2)) * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) + t⁻¹ * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) := by ring
      _ ≤ 24 / (Real.pi * r ^ 4) + 8 / (Real.pi * r ^ 4) := by linarith
      _ = B := by dsimp [B]; ring
  have hIBP : m ^ 2 * freeGreenR2 m (x, y) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * Kt t := by
    have hφ0 : Tendsto (fun t => Real.exp (-(m ^ 2) * t) * K t (x, y)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.tendsto (x := (0 : ℝ)))).const_mul (8 / (Real.pi * d ^ 4)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht; have hd_sq : d ^ 2 = x ^ 2 + y ^ 2 := euclidNorm2D_sq (x, y)
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [K]; positivity)]
      have he1 : Real.exp (-(m ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
      let W := d ^ 2 / (4 * t)
      have hW2 : W ^ 2 / 2 ≤ Real.exp W := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp W (by positivity) 2
      have hexp_le : Real.exp (-W) ≤ 32 * t ^ 2 / d ^ 4 := by
        rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hW2).trans_eq (by dsimp [W]; field_simp [hd.ne', ht0.ne']; ring)
      calc Real.exp (-(m ^ 2) * t) * K t (x, y) ≤ 1 * K t (x, y) := mul_le_mul_of_nonneg_right he1 (by dsimp [K]; positivity)
        _ = (4 * Real.pi * t)⁻¹ * Real.exp (-W) := by dsimp [K, W]; rw [one_mul, ← hd_sq]
        _ ≤ (4 * Real.pi * t)⁻¹ * (32 * t ^ 2 / d ^ 4) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 8 / (Real.pi * d ^ 4) * t := by field_simp [Real.pi_ne_zero, ht0.ne', hd.ne']; ring
    have hφ_top : Tendsto (fun t => Real.exp (-(m ^ 2) * t) * K t (x, y)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hm)))).mul_const (Real.pi * r ^ 2)⁻¹)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [K]; positivity), show -(m ^ 2) * t = -(m ^ 2 * t) by ring]
      have hsq : r ^ 2 ≤ x ^ 2 + y ^ 2 := by rw [← euclidNorm2D_sq (x, y)]; exact sq_le_sq' (by linarith) hdist
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))) (by positivity)).trans (radial_heat_le_inv_sq hr ht)) (Real.exp_pos _).le
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := (0 : ℝ))
      (f := fun t => Real.exp (-(m ^ 2) * t) * K t (x, y))
      (f' := fun t => Real.exp (-(m ^ 2) * t) * (Kt t - m ^ 2 * K t (x, y)))
      (by
        rw [ContinuousWithinAt, show Real.exp (-(m ^ 2) * 0) * K 0 (x, y) = 0 by simp [K]]
        have hici : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by ext t; simp [le_iff_eq_or_lt, eq_comm]
        rw [hici, nhdsWithin_insert]
        exact Filter.tendsto_sup.mpr ⟨by simp only [tendsto_pure_left, mul_zero, inv_zero, zero_mul, K]; exact fun _ hs => mem_of_mem_nhds hs, hφ0⟩)
      (fun t ht => hKt_deriv t ht)
      ((hKt_int.sub ((hgreen_int (x, y) (by linarith)).const_mul (m ^ 2))).congr_fun
        (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi) hφ_top
    rw [show Real.exp (-(m ^ 2) * 0) * K 0 (x, y) = 0 by simp [K], sub_zero] at h0
    have hsp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * (Kt t - m ^ 2 * K t (x, y)) =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * Kt t) -
        m ^ 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * K t (x, y) := by
      rw [← integral_const_mul, ← integral_sub hKt_int ((hgreen_int (x, y) (by linarith)).const_mul (m ^ 2))]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hsp] at h0; rw [hfgK]; linarith
  have h1d_err : ∀ (t : ℝ), 0 < t → ∀ (u v : ℝ), u ^ 2 + v ^ 2 = d ^ 2 →
      |δ⁻¹ ^ 2 * (K t (u + δ, v) + K t (u - δ, v) - 2 * K t (u, v)) - ((u ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (u, v))| ≤
        (10000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-d ^ 2 / (16 * t)) := fun t ht u v huv => by
    let a : ℝ := (4 * t)⁻¹; have ha : 0 < a := by positivity
    let c0 : ℝ := (4 * Real.pi * t)⁻¹ * Real.exp (-a * v ^ 2)
    let f : ℝ → ℝ := fun s => c0 * Real.exp (-a * s ^ 2)
    let f₁ : ℝ → ℝ := fun s => c0 * ((-2 * a * s) * Real.exp (-a * s ^ 2))
    let f₂ : ℝ → ℝ := fun s => c0 * ((4 * a ^ 2 * s ^ 2 - 2 * a) * Real.exp (-a * s ^ 2))
    let f₃ : ℝ → ℝ := fun s => c0 * ((12 * a ^ 2 * s - 8 * a ^ 3 * s ^ 3) * Real.exp (-a * s ^ 2))
    let f₄ : ℝ → ℝ := fun s => c0 * ((16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2 + 12 * a ^ 2) * Real.exp (-a * s ^ 2))
    have hexp_d : ∀ s, HasDerivAt (fun w => Real.exp (-a * w ^ 2)) ((-2 * a * s) * Real.exp (-a * s ^ 2)) s := fun s =>
      (((hasDerivAt_pow 2 s).const_mul (-a)).exp).congr_deriv (by ring)
    have hd1 : ∀ s, HasDerivAt f (f₁ s) s := fun s => (hexp_d s).const_mul c0
    have hd2 : ∀ s, HasDerivAt f₁ (f₂ s) s := fun s =>
      ((((hasDerivAt_id s).const_mul (-2 * a)).mul (hexp_d s)).const_mul c0).congr_deriv (by dsimp [f₂]; ring)
    have hd3 : ∀ s, HasDerivAt f₂ (f₃ s) s := fun s =>
      ((((((hasDerivAt_pow 2 s).const_mul (4 * a ^ 2)).sub_const (2 * a)).mul (hexp_d s)).const_mul c0)).congr_deriv (by dsimp [f₃]; ring)
    have hd4 : ∀ s, HasDerivAt f₃ (f₄ s) s := fun s =>
      ((((((hasDerivAt_id s).const_mul (12 * a ^ 2)).sub ((hasDerivAt_pow 3 s).const_mul (8 * a ^ 3))).mul (hexp_d s)).const_mul c0)).congr_deriv (by dsimp [f₄]; ring)
    let M : ℝ := (5000000 / (Real.pi * r ^ 6)) * Real.exp (-d ^ 2 / (16 * t))
    have hM : ∀ s ∈ Set.Icc (u - δ) (u + δ), |f₄ s| ≤ M := fun s hs => by
      have hsv : d ^ 2 / 2 ≤ s ^ 2 + v ^ 2 := by
        have hdu : |u - s| ≤ d / 4 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have htri := euclidNorm2D_add_le (s, v) (u - s, 0)
        have h1 : euclidNorm2D (s + (u - s), v + 0) = d := by unfold euclidNorm2D; rw [add_sub_cancel, add_zero, huv, Real.sqrt_sq hd.le]
        have h2 : euclidNorm2D (u - s, 0) = |u - s| := by unfold euclidNorm2D; simp [Real.sqrt_sq_eq_abs]
        rw [h1, h2] at htri
        have hsq := sq_le_sq' (by linarith [euclidNorm2D_nonneg (s, v)]) (show 3 / 4 * d ≤ euclidNorm2D (s, v) by linarith)
        rw [euclidNorm2D_sq] at hsq; nlinarith
      have hsr : r ^ 2 / 2 ≤ s ^ 2 + v ^ 2 := by nlinarith [sq_le_sq' (by linarith : -d ≤ r) hdist]
      let W := a * (s ^ 2 + v ^ 2)
      have hW_pos : 0 < W := mul_pos ha (by linarith [sq_pos_of_pos hr])
      have hw_le : a * s ^ 2 ≤ W := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg v]) ha.le
      have hW_e1 : W / 4 ≤ Real.exp (W / 4) := by linarith [Real.add_one_le_exp (W / 4)]
      have hW_e2 : (W / 4) ^ 2 / 2 ≤ Real.exp (W / 4) := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (W / 4) (by positivity) 2
      have hW_e3 : (W / 4) ^ 3 / 6 ≤ Real.exp (W / 4) := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (W / 4) (by positivity) 3
      have h1_e : (1 : ℝ) ≤ Real.exp (W / 4) := Real.one_le_exp (by positivity)
      have hpoly : |16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2 + 12 * a ^ 2| ≤ 716 * a ^ 2 * Real.exp (W / 4) := by
        have h1 := abs_add_le (16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2) (12 * a ^ 2); have h2 := abs_sub (16 * a ^ 4 * s ^ 4) (48 * a ^ 3 * s ^ 2)
        rw [abs_of_nonneg (by positivity : 0 ≤ 12 * a ^ 2)] at h1
        rw [abs_of_nonneg (by positivity : 0 ≤ 16 * a ^ 4 * s ^ 4), abs_of_nonneg (by positivity : 0 ≤ 48 * a ^ 3 * s ^ 2)] at h2
        have hws2 : (a * s ^ 2) ^ 2 ≤ W ^ 2 := sq_le_sq' (by linarith [mul_nonneg ha.le (sq_nonneg s)]) hw_le
        calc |16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2 + 12 * a ^ 2| ≤ a ^ 2 * (16 * (a * s ^ 2) ^ 2 + 48 * (a * s ^ 2) + 12) := by linarith
          _ ≤ a ^ 2 * (16 * (32 * Real.exp (W / 4)) + 48 * (4 * Real.exp (W / 4)) + 12 * Real.exp (W / 4)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
          _ = 716 * a ^ 2 * Real.exp (W / 4) := by ring
      have ha3 : a ^ 3 * Real.exp (-(W / 4)) ≤ 3072 / r ^ 6 := by
        rw [Real.exp_neg]
        have h384 : W ^ 3 * (Real.exp (W / 4))⁻¹ ≤ 384 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        rw [show a ^ 3 = W ^ 3 / (s ^ 2 + v ^ 2) ^ 3 by dsimp [W]; field_simp [(by linarith [sq_pos_of_pos hr] : s ^ 2 + v ^ 2 ≠ 0)], div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right h384 (by positivity)).trans
          ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hsr 3)).trans_eq (by field_simp [hr.ne']; ring))
      have he_d : Real.exp (-(W / 2)) ≤ Real.exp (-d ^ 2 / (16 * t)) := Real.exp_le_exp.mpr (by
        rw [show -(W / 2) = -((s ^ 2 + v ^ 2) / (8 * t)) by dsimp [W, a]; field_simp [ht.ne']; ring,
          show -d ^ 2 / (16 * t) = -((d ^ 2 / 2) / (8 * t)) by field_simp [ht.ne']; ring]
        exact neg_le_neg (div_le_div_of_nonneg_right hsv (by positivity)))
      have hexp_split : Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2) * Real.exp (W / 4) =
          Real.exp (-(W / 4)) * Real.exp (-(W / 2)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [W]; ring
      have hf4_abs : |f₄ s| = (a / Real.pi) * |16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2 + 12 * a ^ 2| * (Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2)) := by
        dsimp [f₄, c0, a]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi * t)⁻¹),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          show (4 * Real.pi * t)⁻¹ = (4 * t)⁻¹ / Real.pi by field_simp [Real.pi_ne_zero, ht.ne']]; ring
      rw [hf4_abs]
      calc (a / Real.pi) * |16 * a ^ 4 * s ^ 4 - 48 * a ^ 3 * s ^ 2 + 12 * a ^ 2| * (Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2))
          ≤ (a / Real.pi) * (716 * a ^ 2 * Real.exp (W / 4)) * (Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)
        _ = (716 / Real.pi) * ((a ^ 3 * Real.exp (-(W / 4))) * Real.exp (-(W / 2))) := by
            rw [show (a / Real.pi) * (716 * a ^ 2 * Real.exp (W / 4)) * (Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2)) =
              (716 / Real.pi) * (a ^ 3 * (Real.exp (-a * v ^ 2) * Real.exp (-a * s ^ 2) * Real.exp (W / 4))) by ring, hexp_split]; ring
        _ ≤ (716 / Real.pi) * ((3072 / r ^ 6) * Real.exp (-d ^ 2 / (16 * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha3 he_d (Real.exp_pos _).le (by positivity)) (by positivity)
        _ ≤ M := by
            dsimp [M]
            calc (716 / Real.pi) * ((3072 / r ^ 6) * Real.exp (-d ^ 2 / (16 * t)))
                = (716 * 3072) * ((Real.pi * r ^ 6)⁻¹ * Real.exp (-d ^ 2 / (16 * t))) := by field_simp [Real.pi_ne_zero, hr.ne']
              _ ≤ 5000000 * ((Real.pi * r ^ 6)⁻¹ * Real.exp (-d ^ 2 / (16 * t))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = 5000000 / (Real.pi * r ^ 6) * Real.exp (-d ^ 2 / (16 * t)) := by field_simp [Real.pi_ne_zero, hr.ne']
    have hsd := second_diff_sub_deriv2_le hδ hd1 hd2 hd3 hd4 hM
    have hfeq : ∀ s, f s = K t (s, v) := fun s => by dsimp [f, c0, K, a]; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [ht.ne']; ring
    have hf2eq : f₂ u = (u ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (u, v) := by rw [← hfeq u]; dsimp [f₂, f, a]; field_simp [ht.ne']; ring
    rw [hfeq, hfeq, hfeq, hf2eq] at hsd; exact hsd.trans_eq (by dsimp [M]; ring)
  have hlap_eq : discMassLap δ m (fun w => freeGreenR2 m ((latticeScale δ w).1 - p.1, (latticeScale δ w).2 - p.2)) z =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) *
        ((Kt t - δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y))) -
          δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y))) := by
    have hshift : ∀ e : ℤ × ℤ, ((latticeScale δ (z + e)).1 - p.1, (latticeScale δ (z + e)).2 - p.2) =
        (x + δ * (e.1 : ℝ), y + δ * (e.2 : ℝ)) := fun e => by ext <;> simp [x, y, latticeScale, mul_add] <;> ring
    have hsum_nn : ∑ e ∈ nnDirs, freeGreenR2 m ((latticeScale δ (z + e)).1 - p.1, (latticeScale δ (z + e)).2 - p.2) =
        freeGreenR2 m (x + δ, y) + freeGreenR2 m (x - δ, y) + freeGreenR2 m (x, y + δ) + freeGreenR2 m (x, y - δ) := by
      rw [sum_nnDirs]; simp_rw [hshift]; simp [sub_eq_add_neg]
    have hdisc : discMassLap δ m (fun w => freeGreenR2 m ((latticeScale δ w).1 - p.1, (latticeScale δ w).2 - p.2)) z =
        m ^ 2 * freeGreenR2 m (x, y) - δ⁻¹ ^ 2 * (freeGreenR2 m (x + δ, y) + freeGreenR2 m (x - δ, y) - 2 * freeGreenR2 m (x, y)) -
          δ⁻¹ ^ 2 * (freeGreenR2 m (x, y + δ) + freeGreenR2 m (x, y - δ) - 2 * freeGreenR2 m (x, y)) := by
      unfold discMassLap; rw [hsum_nn]; ring
    rw [hdisc, hIBP]
    have hi0 := hgreen_int (x, y) (by linarith)
    have hip1 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x + δ, y)) (Set.Ioi 0) volume := by
      have h := hneigh (1, 0) (by simp [nnDirs]); rw [hshift] at h; exact hgreen_int (x + δ, y) (by simpa using h)
    have him1 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x - δ, y)) (Set.Ioi 0) volume := by
      have h := hneigh (-1, 0) (by simp [nnDirs]); rw [hshift] at h; exact hgreen_int (x - δ, y) (by simpa [sub_eq_add_neg] using h)
    have hip2 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x, y + δ)) (Set.Ioi 0) volume := by
      have h := hneigh (0, 1) (by simp [nnDirs]); rw [hshift] at h; exact hgreen_int (x, y + δ) (by simpa using h)
    have him2 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x, y - δ)) (Set.Ioi 0) volume := by
      have h := hneigh (0, -1) (by simp [nnDirs]); rw [hshift] at h; exact hgreen_int (x, y - δ) (by simpa [sub_eq_add_neg] using h)
    have hipm1 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x + δ, y) + Real.exp (-(m ^ 2) * t) * K t (x - δ, y)) (Set.Ioi 0) volume := hip1.add him1
    have hipm2 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t (x, y + δ) + Real.exp (-(m ^ 2) * t) * K t (x, y - δ)) (Set.Ioi 0) volume := hip2.add him2
    have h2i0 : IntegrableOn (fun t => 2 * (Real.exp (-(m ^ 2) * t) * K t (x, y))) (Set.Ioi 0) volume := hi0.const_mul 2
    have hdx1 : IntegrableOn (fun t => δ⁻¹ ^ 2 * ((Real.exp (-(m ^ 2) * t) * K t (x + δ, y) + Real.exp (-(m ^ 2) * t) * K t (x - δ, y)) - 2 * (Real.exp (-(m ^ 2) * t) * K t (x, y)))) (Set.Ioi 0) volume := (hipm1.sub h2i0).const_mul (δ⁻¹ ^ 2)
    have hdx2 : IntegrableOn (fun t => δ⁻¹ ^ 2 * ((Real.exp (-(m ^ 2) * t) * K t (x, y + δ) + Real.exp (-(m ^ 2) * t) * K t (x, y - δ)) - 2 * (Real.exp (-(m ^ 2) * t) * K t (x, y)))) (Set.Ioi 0) volume := (hipm2.sub h2i0).const_mul (δ⁻¹ ^ 2)
    have hsub1 : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * Kt t - δ⁻¹ ^ 2 * ((Real.exp (-(m ^ 2) * t) * K t (x + δ, y) + Real.exp (-(m ^ 2) * t) * K t (x - δ, y)) - 2 * (Real.exp (-(m ^ 2) * t) * K t (x, y)))) (Set.Ioi 0) volume := hKt_int.sub hdx1
    simp_rw [hfgK]
    rw [← integral_add hip1 him1, ← integral_const_mul 2, ← integral_sub hipm1 h2i0, ← integral_const_mul (δ⁻¹ ^ 2),
      ← integral_add hip2 him2, ← integral_sub hipm2 h2i0, ← integral_const_mul (δ⁻¹ ^ 2),
      ← integral_sub hKt_int hdx1, ← integral_sub hsub1 hdx2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [hlap_eq]
  have hpt_err : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(m ^ 2) * t) *
      ((Kt t - δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y))) -
        δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y)))‖ ≤
      (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * t) := fun t ht => by
    have ht0 : 0 < t := ht
    have hKsym : ∀ a b : ℝ, K t (a, b) = K t (b, a) := fun a b => by dsimp [K]; rw [add_comm (a ^ 2)]
    have he1 := h1d_err t ht0 x y (euclidNorm2D_sq (x, y)).symm
    have he2 := h1d_err t ht0 y x (by rw [add_comm, euclidNorm2D_sq (x, y)])
    rw [hKsym (y + δ) x, hKsym (y - δ) x, hKsym y x] at he2
    have hKt_split : (Kt t - δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y))) -
        δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y)) =
        -((δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y)) - ((x ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (x, y))) +
          (δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y)) - ((y ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (x, y)))) := by
      dsimp [Kt]; field_simp [ht0.ne']; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hKt_split, abs_neg]
    have hsum_e : |((δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y)) - ((x ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (x, y))) +
        (δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y)) - ((y ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * K t (x, y))))| ≤
        (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-d ^ 2 / (16 * t)) :=
      (abs_add_le _ _).trans ((add_le_add he1 he2).trans_eq (by ring))
    have hamgm : Real.exp (-(m ^ 2) * t) * Real.exp (-d ^ 2 / (16 * t)) ≤ Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (2 * m * t - d) ^ 2 / (16 * t) := by positivity
      have hid : (m ^ 2 / 2) * t + d ^ 2 / (16 * t) - m * d / 4 = (2 * m * t - d) ^ 2 / (16 * t) + (m ^ 2 / 4) * t := by field_simp [ht0.ne']; ring
      have hnd : -d ^ 2 / (16 * t) = -(d ^ 2 / (16 * t)) := by ring
      have : 0 ≤ (m ^ 2 / 4) * t := by positivity
      linarith
    calc Real.exp (-(m ^ 2) * t) * |_ + _|
        ≤ Real.exp (-(m ^ 2) * t) * ((20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-d ^ 2 / (16 * t))) := mul_le_mul_of_nonneg_left hsum_e (Real.exp_pos _).le
      _ = (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * (Real.exp (-(m ^ 2) * t) * Real.exp (-d ^ 2 / (16 * t))) := by ring
      _ ≤ (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * (Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * t)) := mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * t) := by ring
  have hdom_int : IntegrableOn (fun t => (20000000 / (Real.pi * r ^ 6)) * δ ^ 2 * Real.exp (-m * d / 4) * Real.exp (-(m ^ 2 / 2) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -(m ^ 2 / 2) < 0 by nlinarith [sq_pos_of_pos hm]) 0).const_mul _
  have hint_err : IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) *
      ((Kt t - δ⁻¹ ^ 2 * (K t (x + δ, y) + K t (x - δ, y) - 2 * K t (x, y))) -
        δ⁻¹ ^ 2 * (K t (x, y + δ) + K t (x, y - δ) - 2 * K t (x, y)))) (Set.Ioi 0) volume :=
    hdom_int.mono' (by dsimp [Kt, K]; fun_prop : Measurable _).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt_err t ht)
  have hle := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_err.norm hdom_int measurableSet_Ioi hpt_err)
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul (show 0 < m ^ 2 / 2 by positivity) 0, mul_zero, Real.exp_zero, one_mul] at hle
  exact hle.trans_eq (by field_simp [Real.pi_ne_zero, hm.ne', hr.ne']; ring)

/-- **Uniform `O(δ²)` Discrete Massive Laplacian Consistency of `rotSquareHarmonicCorr`:**
for every `y ∈ rotSquare θ a L`, there exists `C ≥ 0` such that for all `0 < δ ≤ dist(y, ∂Ω) / 8`
and all `x ∈ Λ_δ(Ω)`, `|((-Δ_δ + m²) H_Ω(δ·, y))(x)| ≤ C * δ²`. -/
theorem abs_discMassLap_rotSquareHarmonicCorr_le {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {y : ℝ × ℝ} (hy : y ∈ rotSquare θ a L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ rotSquareBoundaryDist θ a L y / 8 →
      ∀ x ∈ latticeSites δ (rotSquare θ a L),
        |discMassLap δ m (fun w => rotSquareHarmonicCorr m θ a L (latticeScale δ w) y) x| ≤ C * δ ^ 2 := by
  let r := rotSquareBoundaryDist θ a L y
  have hr : 0 < r := rotSquareBoundaryDist_pos_of_mem hy
  let A : ℝ := (40000000 / (Real.pi * m ^ 2 * (r / 2) ^ 6)) * Real.exp (3 * m * L / 4)
  have hsum_e : Summable (fun idx : ImgIdx => Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ)))) :=
    summable_imgIdx_exp (by positivity)
  refine ⟨A * ∑' idx : ImgIdx, Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))),
    mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le), fun {δ} hδ hδr x hx => ?_⟩
  have hbox_w : ∀ w : ℤ × ℤ, euclidNorm2D ((latticeScale δ w).1 - (latticeScale δ x).1, (latticeScale δ w).2 - (latticeScale δ x).2) ≤ δ →
      let u := euclidIsomInv θ a (latticeScale δ w); -(r / 2) ≤ u.1 ∧ u.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u.2 ∧ u.2 ≤ L + r / 2 := fun w hw => by
    have hx_in : euclidIsomInv θ a (latticeScale δ x) ∈ openSquare L :=
      (mem_rotSquare_iff θ a L _).mp ((mem_latticeSites hδ (isBounded_rotSquare θ a L)).mp hx)
    have hdu : euclidNorm2D ((euclidIsomInv θ a (latticeScale δ w)).1 - (euclidIsomInv θ a (latticeScale δ x)).1,
        (euclidIsomInv θ a (latticeScale δ w)).2 - (euclidIsomInv θ a (latticeScale δ x)).2) ≤ δ := by
      rwa [euclidNorm2D_euclidIsomInv_sub]
    have h1 : |(euclidIsomInv θ a (latticeScale δ w)).1 - (euclidIsomInv θ a (latticeScale δ x)).1| ≤ δ := by
      refine le_trans ?_ hdu; unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((euclidIsomInv θ a (latticeScale δ w)).2 - (euclidIsomInv θ a (latticeScale δ x)).2)])
    have h2 : |(euclidIsomInv θ a (latticeScale δ w)).2 - (euclidIsomInv θ a (latticeScale δ x)).2| ≤ δ := by
      refine le_trans ?_ hdu; unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((euclidIsomInv θ a (latticeScale δ w)).1 - (euclidIsomInv θ a (latticeScale δ x)).1)])
    have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
    exact ⟨by linarith [hx_in.1], by linarith [hx_in.2.1], by linarith [hx_in.2.2.1], by linarith [hx_in.2.2.2]⟩
  have hsum_w : ∀ w : ℤ × ℤ, euclidNorm2D ((latticeScale δ w).1 - (latticeScale δ x).1, (latticeScale δ w).2 - (latticeScale δ x).2) ≤ δ →
      Summable (fun idx : ImgIdx => if idx = idIdx then 0 else
        imgSign idx * freeGreenR2 m ((latticeScale δ w).1 - (rotImgPt θ a L idx y).1, (latticeScale δ w).2 - (rotImgPt θ a L idx y).2)) :=
    fun w hw => summable_rotSquareHarmonicCorr hm hL hy (hbox_w w hw)
  have hsum0 := hsum_w x (by simp [euclidNorm2D, hδ.le])
  have hsum_e_nn : ∀ e ∈ nnDirs, Summable (fun idx : ImgIdx => if idx = idIdx then 0 else
      imgSign idx * freeGreenR2 m ((latticeScale δ (x + e)).1 - (rotImgPt θ a L idx y).1, (latticeScale δ (x + e)).2 - (rotImgPt θ a L idx y).2)) := fun e he => by
    refine hsum_w (x + e) ?_
    have hd1 : ((latticeScale δ (x + e)).1 - (latticeScale δ x).1, (latticeScale δ (x + e)).2 - (latticeScale δ x).2) =
        (δ * (e.1 : ℝ), δ * (e.2 : ℝ)) := by ext <;> simp [latticeScale, mul_add]
    rw [hd1]; rcases e with ⟨e1, e2⟩
    simp only [nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [euclidNorm2D, Real.sqrt_sq hδ.le]
  let T : ImgIdx → ℝ := fun idx => if idx = idIdx then 0 else
    imgSign idx * discMassLap δ m (fun w => freeGreenR2 m ((latticeScale δ w).1 - (rotImgPt θ a L idx y).1, (latticeScale δ w).2 - (rotImgPt θ a L idx y).2)) x
  have hlap_tsum : discMassLap δ m (fun w => rotSquareHarmonicCorr m θ a L (latticeScale δ w) y) x = -∑' idx : ImgIdx, T idx := by
    unfold discMassLap rotSquareHarmonicCorr
    simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun e he => (hsum_e_nn e he).mul_left (δ⁻¹ ^ 2)]
    have hL := hsum0.mul_left (4 * δ⁻¹ ^ 2 + m ^ 2)
    have hR : Summable (fun idx => ∑ e ∈ nnDirs, δ⁻¹ ^ 2 * if idx = idIdx then 0 else
        imgSign idx * freeGreenR2 m ((latticeScale δ (x + e)).1 - (rotImgPt θ a L idx y).1, (latticeScale δ (x + e)).2 - (rotImgPt θ a L idx y).2)) :=
      summable_sum fun e he => (hsum_e_nn e he).mul_left (δ⁻¹ ^ 2)
    rw [neg_add_eq_sub, ← neg_sub, ← hL.tsum_sub hR]; congr 1; refine tsum_congr fun idx => ?_
    dsimp [T]; by_cases h : idx = idIdx
    · simp [h]
    · simp only [h, ↓reduceIte, ← Finset.mul_sum]; unfold discMassLap; ring
  have hT_bd : ∀ idx : ImgIdx, |T idx| ≤ (A * δ ^ 2) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) := fun idx => by
    by_cases h : idx = idIdx
    · simp only [T, h, ↓reduceIte, abs_zero]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    · simp only [T, h, ↓reduceIte, abs_mul]
      have hsign : |imgSign idx| = 1 := by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp
      rw [hsign, one_mul]
      have hsep := imgPt_dist_ge hL ((mem_rotSquare_iff θ a L y).mp hy) (hbox_w x (by simp [euclidNorm2D, hδ.le])) h
      have hdeq := rotImgPt_dist_eq θ a L idx (latticeScale δ x) y
      have hlap := abs_discMassLap_freeGreenR2_le hm (half_pos hr) hδ (by linarith) (rotImgPt θ a L idx y) x (hdeq.symm ▸ hsep.1)
      rw [hdeq] at hlap
      have hexp : Real.exp (-m * euclidNorm2D ((euclidIsomInv θ a (latticeScale δ x)).1 - (imgPt L idx (euclidIsomInv θ a y)).1,
          (euclidIsomInv θ a (latticeScale δ x)).2 - (imgPt L idx (euclidIsomInv θ a y)).2) / 4) ≤
          Real.exp (3 * m * L / 4) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hsep.2])
      exact hlap.trans (by dsimp [A]; nlinarith [show 0 ≤ (40000000 / (Real.pi * m ^ 2 * (r / 2) ^ 6)) * δ ^ 2 by positivity])
  have hT_sum : Summable (fun idx => ‖T idx‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun idx => by simpa [Real.norm_eq_abs] using hT_bd idx) (hsum_e.mul_left _)
  rw [hlap_tsum, abs_neg]
  calc |∑' idx : ImgIdx, T idx| ≤ ∑' idx : ImgIdx, ‖T idx‖ := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hT_sum
    _ ≤ ∑' idx : ImgIdx, (A * δ ^ 2) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) :=
        hT_sum.tsum_le_tsum (fun idx => by simpa [Real.norm_eq_abs] using hT_bd idx) (hsum_e.mul_left _)
    _ = (A * ∑' idx : ImgIdx, Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ)))) * δ ^ 2 := by rw [tsum_mul_left]; ring

/-! ### 3. Lipschitz Continuity of `freeGreenR2` and `rotSquareHarmonicCorr` -/

/-- Explicit Lipschitz bound for `freeGreenR2 m` on any segment staying at distance `≥ r > 0` from `0`. -/
theorem lipschitz_freeGreenR2 {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {x₁ x₂ : ℝ × ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, r ≤ euclidNorm2D (x₁.1 + s * (x₂.1 - x₁.1), x₁.2 + s * (x₂.2 - x₁.2))) :
    |freeGreenR2 m x₂ - freeGreenR2 m x₁| ≤
      (64 / (Real.pi * m ^ 2 * r ^ 3)) * Real.exp (-m * r / 4) *
        euclidNorm2D (x₂.1 - x₁.1, x₂.2 - x₁.2) := by
  let K : ℝ → ℝ × ℝ → ℝ := fun t w => (4 * Real.pi * t)⁻¹ * Real.exp (-((w.1 ^ 2 + w.2 ^ 2) / (4 * t)))
  have hfgK : ∀ w : ℝ × ℝ, freeGreenR2 m w = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * K t w := fun w => by
    rw [freeGreenR2_eq_radial]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by dsimp [K]; ring
  have hint : ∀ w : ℝ × ℝ, r ≤ euclidNorm2D w → IntegrableOn (fun t => Real.exp (-(m ^ 2) * t) * K t w) (Set.Ioi 0) volume := fun w hw => by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul (Real.pi * r ^ 2)⁻¹).mono'
      (by dsimp [K]; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [K]; positivity), mul_comm (Real.exp _)]
    have hsq : r ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by rw [← euclidNorm2D_sq w]; exact sq_le_sq' (by linarith [euclidNorm2D_nonneg w]) hw
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))) (by positivity)).trans (radial_heat_le_inv_sq hr ht0)) (Real.exp_pos _).le
  have h1 : freeGreenR2 m x₂ - freeGreenR2 m x₁ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * (K t x₂ - K t x₁) := by
    rw [hfgK, hfgK, ← integral_sub (hint x₂ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)) (hint x₁ (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [h1]
  let dx := x₂.1 - x₁.1; let dy := x₂.2 - x₁.2; let len := euclidNorm2D (dx, dy); have hlen_nn : 0 ≤ len := euclidNorm2D_nonneg _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(m ^ 2) * t) * (K t x₂ - K t x₁)‖ ≤
      (32 / (Real.pi * r ^ 3)) * Real.exp (-m * r / 4) * len * Real.exp (-(m ^ 2 / 2) * t) := fun t ht => by
    have ht0 : 0 < t := ht
    let γ : ℝ → ℝ × ℝ := fun s => (x₁.1 + s * dx, x₁.2 + s * dy)
    let φ : ℝ → ℝ := fun s => K t (γ s)
    let φ' : ℝ → ℝ := fun s => -(((γ s).1 * dx + (γ s).2 * dy) / (2 * t)) * K t (γ s)
    have hderiv : ∀ s, HasDerivAt φ (φ' s) s := fun s => by
      have hd1 : HasDerivAt (fun s => (γ s).1) dx s := (((hasDerivAt_id s).mul_const dx).const_add x₁.1).congr_deriv (one_mul dx)
      have hd2 : HasDerivAt (fun s => (γ s).2) dy s := (((hasDerivAt_id s).mul_const dy).const_add x₁.2).congr_deriv (one_mul dy)
      have hsq : HasDerivAt (fun s => -(((γ s).1 ^ 2 + (γ s).2 ^ 2) / (4 * t))) (-(((γ s).1 * dx + (γ s).2 * dy) / (2 * t))) s :=
        ((((hd1.pow 2).add (hd2.pow 2)).div_const (4 * t)).neg).congr_deriv (by field_simp [ht0.ne']; ring)
      exact ((hsq.exp).const_mul (4 * Real.pi * t)⁻¹).congr_deriv (by dsimp [K, φ']; ring)
    have hφ'_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ' s| ≤ (32 / (Real.pi * r ^ 3)) * len * Real.exp (-r ^ 2 / (8 * t)) := fun s hs => by
      have hds := hseg s hs; set ds := euclidNorm2D (γ s); have hds_pos : 0 < ds := lt_of_lt_of_le hr hds
      have hcs : |(γ s).1 * dx + (γ s).2 * dy| ≤ ds * len := by
        rw [← Real.sqrt_sq_eq_abs]; dsimp only [ds, len, euclidNorm2D]; rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((γ s).1 * dy - (γ s).2 * dx)])
      let W := ds ^ 2 / (4 * t); have hW_pos : 0 < W := by positivity
      have hW2 : (W / 2) ^ 2 / 2 ≤ Real.exp (W / 2) := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (W / 2) (by positivity) 2
      have he_r : Real.exp (-(W / 2)) ≤ Real.exp (-r ^ 2 / (8 * t)) :=
        Real.exp_le_exp.mpr (by
          have h1 : -(W / 2) = -(ds ^ 2 / (8 * t)) := by dsimp [W]; field_simp [ht0.ne']; ring
          have h2 : -r ^ 2 / (8 * t) = -(r ^ 2 / (8 * t)) := by ring
          rw [h1, h2]; exact neg_le_neg (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hds) (by positivity)))
      have hsplit : Real.exp (-W) = (Real.exp (W / 2))⁻¹ * Real.exp (-(W / 2)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      have hW_bd : W ^ 2 * (Real.exp (W / 2))⁻¹ ≤ 8 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hid : (ds / (2 * t)) * (4 * Real.pi * t)⁻¹ = (2 / (Real.pi * ds ^ 3)) * W ^ 2 := by
        dsimp [W]; field_simp [Real.pi_ne_zero, ht0.ne', hds_pos.ne']; ring
      have h3 : r ^ 3 ≤ ds ^ 3 := pow_le_pow_left₀ hr.le hds 3
      dsimp only [φ', K]; rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * t),
        abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * t)⁻¹ * Real.exp (-(((γ s).1 ^ 2 + (γ s).2 ^ 2) / (4 * t)))),
        ← euclidNorm2D_sq (γ s)]
      calc |(γ s).1 * dx + (γ s).2 * dy| / (2 * t) * ((4 * Real.pi * t)⁻¹ * Real.exp (-W))
          ≤ (ds * len) / (2 * t) * ((4 * Real.pi * t)⁻¹ * Real.exp (-W)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcs (by positivity)) (by positivity)
        _ = (2 / (Real.pi * ds ^ 3)) * (W ^ 2 * (Real.exp (W / 2))⁻¹) * Real.exp (-(W / 2)) * len := by
            rw [hsplit, show (ds * len) / (2 * t) * ((4 * Real.pi * t)⁻¹ * ((Real.exp (W / 2))⁻¹ * Real.exp (-(W / 2)))) =
              (ds / (2 * t) * (4 * Real.pi * t)⁻¹) * ((Real.exp (W / 2))⁻¹ * Real.exp (-(W / 2)) * len) by ring, hid]; ring
        _ ≤ (2 / (Real.pi * r ^ 3)) * 8 * Real.exp (-r ^ 2 / (8 * t)) * len :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le)) hW_bd (by positivity) (by positivity)) he_r (Real.exp_pos _).le (by positivity)) hlen_nn
        _ ≤ (32 / (Real.pi * r ^ 3)) * len * Real.exp (-r ^ 2 / (8 * t)) := by
            have : (0 : ℝ) ≤ (Real.pi * r ^ 3)⁻¹ * len * Real.exp (-r ^ 2 / (8 * t)) := by positivity
            have ha1 : (2 / (Real.pi * r ^ 3)) * 8 * Real.exp (-r ^ 2 / (8 * t)) * len = 16 * ((Real.pi * r ^ 3)⁻¹ * len * Real.exp (-r ^ 2 / (8 * t))) := by field_simp [Real.pi_ne_zero, hr.ne']; ring
            have ha2 : (32 / (Real.pi * r ^ 3)) * len * Real.exp (-r ^ 2 / (8 * t)) = 32 * ((Real.pi * r ^ 3)⁻¹ * len * Real.exp (-r ^ 2 / (8 * t))) := by field_simp [Real.pi_ne_zero, hr.ne']
            linarith
    have hmvt := mvt_bound_zero (g := fun s => φ s - φ 0) (g' := φ') zero_le_one (by simp)
      (fun s _ => (hderiv s).sub_const (φ 0)) hφ'_bd 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at hmvt
    have hφ10 : φ 1 - φ 0 = K t x₂ - K t x₁ := by dsimp [φ, γ, dx, dy]; congr 2 <;> ext <;> ring
    rw [hφ10] at hmvt
    have hamgm : Real.exp (-(m ^ 2) * t) * Real.exp (-r ^ 2 / (8 * t)) ≤ Real.exp (-m * r / 4) * Real.exp (-(m ^ 2 / 2) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (2 * m * t - r) ^ 2 / (8 * t) := by positivity
      have hid : (m ^ 2 / 2) * t + r ^ 2 / (8 * t) - m * r / 4 = (2 * m * t - r) ^ 2 / (8 * t) + m * r / 4 := by field_simp [ht0.ne']; ring
      have hnd : -r ^ 2 / (8 * t) = -(r ^ 2 / (8 * t)) := by ring
      have : 0 ≤ m * r / 4 := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(m ^ 2) * t) * |K t x₂ - K t x₁|
        ≤ Real.exp (-(m ^ 2) * t) * ((32 / (Real.pi * r ^ 3)) * len * Real.exp (-r ^ 2 / (8 * t))) := mul_le_mul_of_nonneg_left hmvt (Real.exp_pos _).le
      _ = (32 / (Real.pi * r ^ 3)) * len * (Real.exp (-(m ^ 2) * t) * Real.exp (-r ^ 2 / (8 * t))) := by ring
      _ ≤ (32 / (Real.pi * r ^ 3)) * len * (Real.exp (-m * r / 4) * Real.exp (-(m ^ 2 / 2) * t)) := mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (32 / (Real.pi * r ^ 3)) * Real.exp (-m * r / 4) * len * Real.exp (-(m ^ 2 / 2) * t) := by ring
  have hdom : IntegrableOn (fun t => (32 / (Real.pi * r ^ 3)) * Real.exp (-m * r / 4) * len * Real.exp (-(m ^ 2 / 2) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -(m ^ 2 / 2) < 0 by nlinarith [sq_pos_of_pos hm]) 0).const_mul _
  have hle := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on ((hint x₂ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)).sub (hint x₁ (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)) |>.congr_fun (fun _ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi).norm hdom measurableSet_Ioi hpt)
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul (show 0 < m ^ 2 / 2 by positivity) 0, mul_zero, Real.exp_zero, one_mul] at hle
  exact hle.trans_eq (by field_simp [Real.pi_ne_zero, hm.ne', hr.ne']; ring)

/-- Uniform Lipschitz bound for `x ↦ rotSquareHarmonicCorr m θ a L x y` on the `(r/2)`-neighborhood of `closure Ω`. -/
theorem lipschitz_rotSquareHarmonicCorr {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {y : ℝ × ℝ} (hy : y ∈ rotSquare θ a L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₁ x₂ : ℝ × ℝ,
      (let u₁ := euclidIsomInv θ a x₁; let r := rotSquareBoundaryDist θ a L y; -(r / 2) ≤ u₁.1 ∧ u₁.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u₁.2 ∧ u₁.2 ≤ L + r / 2) →
      (let u₂ := euclidIsomInv θ a x₂; let r := rotSquareBoundaryDist θ a L y; -(r / 2) ≤ u₂.1 ∧ u₂.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u₂.2 ∧ u₂.2 ≤ L + r / 2) →
      |rotSquareHarmonicCorr m θ a L x₂ y - rotSquareHarmonicCorr m θ a L x₁ y| ≤
        K * euclidNorm2D (x₂.1 - x₁.1, x₂.2 - x₁.2) := by
  let r := rotSquareBoundaryDist θ a L y
  have hr : 0 < r := rotSquareBoundaryDist_pos_of_mem hy
  let A : ℝ := (64 / (Real.pi * m ^ 2 * (r / 2) ^ 3)) * Real.exp (3 * m * L / 4)
  have hsum_e : Summable (fun idx : ImgIdx => Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ)))) :=
    summable_imgIdx_exp (by positivity)
  refine ⟨A * ∑' idx : ImgIdx, Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))),
    mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le), fun x₁ x₂ hx₁ hx₂ => ?_⟩
  have hs1 := summable_rotSquareHarmonicCorr hm hL hy hx₁
  have hs2 := summable_rotSquareHarmonicCorr hm hL hy hx₂
  unfold rotSquareHarmonicCorr; rw [neg_sub_neg, ← hs1.tsum_sub hs2]
  have hterm : ∀ idx : ImgIdx, |(if idx = idIdx then 0 else imgSign idx * freeGreenR2 m (x₁.1 - (rotImgPt θ a L idx y).1, x₁.2 - (rotImgPt θ a L idx y).2)) -
      (if idx = idIdx then 0 else imgSign idx * freeGreenR2 m (x₂.1 - (rotImgPt θ a L idx y).1, x₂.2 - (rotImgPt θ a L idx y).2))| ≤
      (A * euclidNorm2D (x₂.1 - x₁.1, x₂.2 - x₁.2)) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) := fun idx => by
    by_cases h : idx = idIdx
    · simp only [h, ↓reduceIte, sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by positivity) (euclidNorm2D_nonneg _)) (Real.exp_pos _).le
    · simp only [h, ↓reduceIte, ← mul_sub, abs_mul]
      have hsign : |imgSign idx| = 1 := by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp
      rw [hsign, one_mul, abs_sub_comm]
      let p := rotImgPt θ a L idx y
      let ridx : ℝ := max (r / 2) (((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ) - 3) * L)
      have hridx : 0 < ridx := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ridx ≤ euclidNorm2D ((x₁.1 - p.1) + s * ((x₂.1 - p.1) - (x₁.1 - p.1)),
          (x₁.2 - p.2) + s * ((x₂.2 - p.2) - (x₁.2 - p.2))) := fun s hs => by
        let xs : ℝ × ℝ := (x₁.1 + s * (x₂.1 - x₁.1), x₁.2 + s * (x₂.2 - x₁.2))
        have hxs_eq : ((x₁.1 - p.1) + s * ((x₂.1 - p.1) - (x₁.1 - p.1)), (x₁.2 - p.2) + s * ((x₂.2 - p.2) - (x₁.2 - p.2))) =
            (xs.1 - p.1, xs.2 - p.2) := by ext <;> dsimp [xs] <;> ring
        rw [hxs_eq, rotImgPt_dist_eq]
        have hinv_aff : euclidIsomInv θ a xs = ((1 - s) * (euclidIsomInv θ a x₁).1 + s * (euclidIsomInv θ a x₂).1,
            (1 - s) * (euclidIsomInv θ a x₁).2 + s * (euclidIsomInv θ a x₂).2) := by
          ext <;> simp [euclidIsomInv, rot2D, xs] <;> ring
        have hbox : -(r / 2) ≤ (euclidIsomInv θ a xs).1 ∧ (euclidIsomInv θ a xs).1 ≤ L + r / 2 ∧
            -(r / 2) ≤ (euclidIsomInv θ a xs).2 ∧ (euclidIsomInv θ a xs).2 ≤ L + r / 2 := by
          rw [hinv_aff]; dsimp only
          have hs0 : 0 ≤ s := hs.1; have hs1' : 0 ≤ 1 - s := by linarith [hs.2]
          exact ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2.1, hx₂.2.1], by nlinarith [hx₁.2.2.1, hx₂.2.2.1], by nlinarith [hx₁.2.2.2, hx₂.2.2.2]⟩
        have hsep := imgPt_dist_ge hL ((mem_rotSquare_iff θ a L y).mp hy) hbox h
        exact max_le hsep.1 hsep.2
      have hlip := lipschitz_freeGreenR2 hm hridx (x₁ := (x₁.1 - p.1, x₁.2 - p.2)) (x₂ := (x₂.1 - p.1, x₂.2 - p.2)) hseg
      have hdsub : ((x₂.1 - p.1) - (x₁.1 - p.1), (x₂.2 - p.2) - (x₁.2 - p.2)) = (x₂.1 - x₁.1, x₂.2 - x₁.2) := by ext <;> ring
      rw [hdsub] at hlip
      have hdiv_le : 64 / (Real.pi * m ^ 2 * ridx ^ 3) ≤ 64 / (Real.pi * m ^ 2 * (r / 2) ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le (le_max_left _ _) 3) (by positivity))
      have hexp_le : Real.exp (-m * ridx / 4) ≤ Real.exp (3 * m * L / 4) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_max_right (r / 2) (((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ) - 3) * L)])
      exact hlip.trans (by
        have hmul := mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
        have hlen := mul_le_mul_of_nonneg_right hmul (euclidNorm2D_nonneg (x₂.1 - x₁.1, x₂.2 - x₁.2))
        dsimp [A]; linarith)
  have hnorm_sum : Summable (fun idx : ImgIdx => ‖(if idx = idIdx then 0 else imgSign idx * freeGreenR2 m (x₁.1 - (rotImgPt θ a L idx y).1, x₁.2 - (rotImgPt θ a L idx y).2)) -
      (if idx = idIdx then 0 else imgSign idx * freeGreenR2 m (x₂.1 - (rotImgPt θ a L idx y).1, x₂.2 - (rotImgPt θ a L idx y).2))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun idx => by simpa [Real.norm_eq_abs] using hterm idx) (hsum_e.mul_left _)
  calc |∑' idx : ImgIdx, _| ≤ ∑' idx : ImgIdx, ‖_‖ := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' idx : ImgIdx, (A * euclidNorm2D (x₂.1 - x₁.1, x₂.2 - x₁.2)) * Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) :=
        hnorm_sum.tsum_le_tsum (fun idx => by simpa [Real.norm_eq_abs] using hterm idx) (hsum_e.mul_left _)
    _ = (A * ∑' idx : ImgIdx, Real.exp (-(m * L / 4) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ)))) * euclidNorm2D (x₂.1 - x₁.1, x₂.2 - x₁.2) := by
        rw [tsum_mul_left]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
