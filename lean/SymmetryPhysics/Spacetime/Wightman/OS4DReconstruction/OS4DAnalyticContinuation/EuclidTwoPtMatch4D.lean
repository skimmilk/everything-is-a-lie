/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidWickMatch4D

/-!
# Positive-Time 2-Point Euclidean-to-Minkowski Wick-Rotation Matching

Establishes `osWightmanDist_euclid_match_two` for all pairs `f g : PosTestFn4D`:

1. `norm_posTestFn_le_pow_time`: proves that every positive-time test function `g : PosTestFn4D`
   vanishes to arbitrary polynomial order `Q` at `t = 0`: `(1 + ‖x‖)^K * ‖g.1 x‖ ≤ C * (x 0)^Q`.
2. `osWightmanDist_euclid_match_two`: shifts `g` by `euclidTimeVec ε` (`ε > 0`), applies
   `osWightmanDist_euclid_match_all`, and passes to `ε → 0⁺` via dominated convergence with
   `norm_posTestFn_le_pow_time` cancelling the `ForwardTube 1` boundary singularity `(y₀ - x₀)^{-Q}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Positive-Time Taylor Vanishing and 2-Point Euclidean–Minkowski Matching -/

/-- Any positive-time Schwartz test function `g : PosTestFn4D` vanishes to every polynomial order
`Q` at `t = 0`: `(1 + ‖x‖) ^ K * ‖g.1 x‖ ≤ C * (x 0) ^ Q` for all `x` with `0 < x 0`. -/
lemma norm_posTestFn_le_pow_time (g : PosTestFn4D) (Q K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Momentum, 0 < x 0 →
      (1 + ‖x‖) ^ K * ‖g.1 x‖ ≤ C * (x 0) ^ Q := by
  have h1d (h : ℝ → ℂ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h) (hzero : ∀ t ≤ 0, h t = 0) :
      ∀ (n : ℕ) (B : ℝ) (_hB : 0 ≤ B) (t : ℝ), 0 ≤ t →
        (∀ s ∈ Set.Icc (0 : ℝ) t, ‖iteratedDeriv n h s‖ ≤ B) →
        ‖h t‖ ≤ B * t ^ n := by
    intro n
    induction n generalizing h with
    | zero =>
      intro B _ t ht hbd
      simpa using hbd t ⟨ht, le_rfl⟩
    | succ n ih =>
      intro B hB t ht hbd
      have hzero_d : ∀ s ≤ 0, deriv h s = 0 := fun s hs => by
        by_cases hs0 : s < 0
        · have hev : h =ᶠ[𝓝 s] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hs0) fun u hu => hzero u (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const]
        · have hs_eq : s = 0 := le_antisymm hs (not_lt.mp hs0); subst hs_eq
          have hlim : Tendsto (deriv h) (𝓝[<] (0 : ℝ)) (𝓝 (deriv h 0)) :=
            ((hcd.continuous_deriv (by simp)).continuousAt).mono_left nhdsWithin_le_nhds
          have h0 : Tendsto (deriv h) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
            tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : u < 0) => by
              have hev : h =ᶠ[𝓝 u] fun _ => (0 : ℂ) :=
                Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv => hzero v (le_of_lt hv)
              exact (hev.deriv_eq.trans (deriv_const _ _)).symm)
          exact tendsto_nhds_unique hlim h0
      have hcd_d : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.mp hcd).2
      have hftc : h t = ∫ s in (0 : ℝ)..t, deriv h s := by
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hcd.differentiable (by simp) s).hasDerivAt)
          ((hcd.continuous_deriv (by simp)).intervalIntegrable 0 t)
        rw [hi, hzero 0 le_rfl, sub_zero]
      rw [hftc]
      have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖deriv h s‖ ≤ B * t ^ n := fun s hs => by
        rw [Set.uIoc_of_le ht] at hs
        have h1 := ih (deriv h) hcd_d hzero_d B hB s hs.1.le fun u hu => by
          rw [← iteratedDeriv_succ']
          exact hbd u ⟨hu.1, hu.2.trans hs.2⟩
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 n) hB)
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
      rw [sub_zero, abs_of_nonneg ht] at hi
      exact hi.trans_eq (by rw [pow_succ]; ring)
  let C₁ : ℝ := ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * SchwartzMap.seminorm ℂ i 0 g.1
  let C₂ : ℝ := (2 : ℝ) ^ K * ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * SchwartzMap.seminorm ℂ i Q g.1
  have hC1_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  have hC2_nn : 0 ≤ C₂ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
  refine ⟨C₁ + C₂, add_nonneg hC1_nn hC2_nn, fun x hx0 => ?_⟩
  by_cases hx1 : 1 ≤ x 0
  · have hpow_ge : (1 : ℝ) ≤ (x 0) ^ Q := one_le_pow₀ hx1
    have h1 : (1 + ‖x‖) ^ K * ‖g.1 x‖ ≤ C₁ := by
      have hbin : (1 + ‖x‖) ^ K = ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * ‖x‖ ^ i := by
        rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin, Finset.sum_mul]; dsimp only [C₁]
      exact Finset.sum_le_sum fun i _ => by
        have hs := SchwartzMap.le_seminorm ℂ i 0 g.1 x; rw [norm_iteratedFDeriv_zero] at hs
        calc (K.choose i : ℝ) * ‖x‖ ^ i * ‖g.1 x‖ = (K.choose i : ℝ) * (‖x‖ ^ i * ‖g.1 x‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    calc (1 + ‖x‖) ^ K * ‖g.1 x‖ ≤ C₁ := h1
      _ ≤ (C₁ + C₂) * 1 := by linarith
      _ ≤ (C₁ + C₂) * (x 0) ^ Q := mul_le_mul_of_nonneg_left hpow_ge (add_nonneg hC1_nn hC2_nn)
  · push Not at hx1
    let line : ℝ → Momentum := fun t => Function.update x 0 t
    let h : ℝ → ℂ := fun t => g.1 (line t)
    have hline_cd : ContDiff ℝ (⊤ : ℕ∞) line := contDiff_pi.mpr fun μ => by
      by_cases hμ : μ = 0
      · subst hμ
        have heq : (fun t : ℝ => line t 0) = fun t => t := funext fun t => by simp [line]
        change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => line t 0); rw [heq]; exact contDiff_id
      · have heq : (fun t : ℝ => line t μ) = fun _ => x μ := funext fun t => by simp [line, hμ]
        change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => line t μ); rw [heq]; exact contDiff_const
    have hcd : ContDiff ℝ (⊤ : ℕ∞) h := (g.1.smooth ⊤).comp hline_cd
    have hzero : ∀ t ≤ 0, h t = 0 := fun t ht => g.2 (line t) (by simpa [line] using ht)
    have hderiv_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (x 0)) :
        (1 + ‖x‖) ^ K * ‖iteratedDeriv Q h s‖ ≤ C₂ := by
      have hnx : 1 + ‖x‖ ≤ 2 * (1 + ‖line s‖) := by
        have hle : ‖x‖ ≤ 1 + ‖line s‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
          by_cases hμ : μ = 0
          · subst hμ; rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith [norm_nonneg (line s)]
          · have heq : line s μ = x μ := by simp [line, hμ]
            rw [← heq]; linarith [norm_le_pi_norm (line s) μ]
        linarith [norm_nonneg (line s)]
      have hiter_eq : ‖iteratedDeriv Q h s‖ ≤ ‖iteratedFDeriv ℝ Q (⇑g.1) (line s)‖ := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hline_aff : line = fun t => line 0 + t • euclidTimeVec 1 := funext fun t => funext fun μ => by
          fin_cases μ <;> simp [line, euclidTimeVec]
        let L : ℝ →L[ℝ] Momentum := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (euclidTimeVec 1)
        have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
          rw [one_mul]; change ‖t • euclidTimeVec 1‖ ≤ ‖t‖
          rw [norm_smul]
          have he1 : ‖euclidTimeVec 1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun μ => by
            fin_cases μ <;> simp [euclidTimeVec]
          exact (mul_le_mul_of_nonneg_left he1 (norm_nonneg t)).trans_eq (mul_one _)
        let gShift : Momentum → ℂ := fun v => g.1 (line 0 + v)
        have hgShift_cd : ContDiff ℝ (⊤ : ℕ∞) gShift := (g.1.smooth ⊤).comp (contDiff_const.add contDiff_id)
        have hcomp : h = gShift ∘ L := funext fun t => by
          change g.1 (line t) = g.1 (line 0 + t • euclidTimeVec 1)
          conv_lhs => rw [hline_aff]
        rw [hcomp, L.iteratedFDeriv_comp_right hgShift_cd s (WithTop.coe_le_coe.mpr le_top)]
        refine ((iteratedFDeriv ℝ Q gShift (L s)).norm_compContinuousLinearMap_le _).trans ?_
        have hshift : iteratedFDeriv ℝ Q gShift (L s) = iteratedFDeriv ℝ Q (⇑g.1) (line s) := by
          have h1 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := ⇑g.1) Q (line 0) (L s)
          have h2 : line 0 + L s = line s := by
            change line 0 + s • euclidTimeVec 1 = line s; conv_rhs => rw [hline_aff]
          simpa [gShift, h2] using h1
        rw [hshift]
        exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL_norm)
          (norm_nonneg _)).trans_eq (mul_one _)
      have hbin : (1 + ‖line s‖) ^ K = ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * ‖line s‖ ^ i := by
        rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      calc (1 + ‖x‖) ^ K * ‖iteratedDeriv Q h s‖
          ≤ (2 * (1 + ‖line s‖)) ^ K * ‖iteratedFDeriv ℝ Q (⇑g.1) (line s)‖ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hnx K) hiter_eq (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ K * ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) *
              (‖line s‖ ^ i * ‖iteratedFDeriv ℝ Q (⇑g.1) (line s)‖) := by
            rw [mul_pow, hbin, mul_assoc, Finset.sum_mul]
            exact congrArg ((2 : ℝ) ^ K * ·) (Finset.sum_congr rfl fun _ _ => by ring)
        _ ≤ C₂ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ i Q g.1 (line s)) (Nat.cast_nonneg _)) (by positivity)
    have hposK : (0 : ℝ) < (1 + ‖x‖) ^ K := by positivity
    have hbd_Q := h1d h hcd hzero Q (C₂ / (1 + ‖x‖) ^ K) (div_nonneg hC2_nn hposK.le) (x 0) hx0.le
      fun s hs => (le_div_iff₀' hposK).mpr (hderiv_le s hs)
    have hlinex : h (x 0) = g.1 x := by
      change g.1 (Function.update x 0 (x 0)) = g.1 x; simp
    rw [hlinex] at hbd_Q
    have hmul := (le_div_iff₀' hposK).mp (by
      calc ‖g.1 x‖ ≤ C₂ / (1 + ‖x‖) ^ K * (x 0) ^ Q := hbd_Q
        _ = (C₂ * (x 0) ^ Q) / (1 + ‖x‖) ^ K := by ring)
    exact hmul.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le Q))

/-- **Positive-Time 2-Point Euclidean–Minkowski Matching (`osWightmanDist_euclid_match_two`):**
For every pair `f g : PosTestFn4D`, `E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], _⟩` equals
`∫ p : Momentum × Momentum, thetaTestFn f.1 p.1 * g.1 p.2 * tubeLaplace 1 ((osWightmanDist E 2).comp (diffLiftCLM 1 unitGauss4D)) (euclidWickDiff1 p.1 p.2)`. -/
theorem osWightmanDist_euclid_match_two (E : OS1975SchwingerSystem4D) (f g : PosTestFn4D) :
    E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
      ∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 ((osWightmanDist E 2).comp (diffLiftCLM 1 unitGauss4D))
            (euclidWickDiff1 p.1 p.2) := by
  rw [osWightmanDist_diffLift]
  have hsep (ε : ℝ) (hε : 0 < ε) : IsTimeSeparated ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec ε) g.1] := by
    refine ⟨ε, hε, fun k x y hx hy => ?_⟩
    fin_cases k
    have hx_neg : x 0 < 0 := by
      by_contra hge; push Not at hge
      have h0 : thetaTestFn f.1 x = 0 := by
        rw [thetaTestFn_apply, star_eq_zero]
        exact f.2 (timeReflect4D x) (by simp [timeReflect4D]; linarith)
      exact hx h0
    have hy_gt : ε < y 0 := by
      by_contra hle; push Not at hle
      have h0 : euclidTransTestFn (euclidTimeVec ε) g.1 y = 0 := by
        rw [euclidTransTestFn_apply]
        exact g.2 (y - euclidTimeVec ε) (by simp [euclidTimeVec]; linarith)
      exact hy h0
    linarith
  have hmem_t (t : ℝ) (ht : 0 ≤ t) :
      prodSchwartz ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec t) g.1] ∈ ZeroAtCoincidences 2 :=
    twoPt_theta_mem_zeroAtCoincidences f (posShiftTime t ht g)
  have hsingle_ord (h : PosTestFn4D) : IsOrderedPosWord [h] := by
    intro x hx; change (∏ k : Fin 1, ([h][k.1]).1 (x k)) = 0
    rw [Fin.prod_univ_one]
    have hle : x 0 0 ≤ 0 := by
      by_contra hgt; push Not at hgt
      apply hx; refine ⟨fun i => by rw [Fin.eq_zero i]; exact hgt, fun i j hij => ?_⟩
      rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact absurd hij (lt_irrefl _)
    exact h.2 (x 0) hle
  let wf : OrderedOSWord := ⟨[f], hsingle_ord f⟩
  let wg : OrderedOSWord := ⟨[g], hsingle_ord g⟩
  have hlhs_lim : Tendsto (fun ε : ℝ =>
      if hε : 0 ≤ ε then E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec ε) g.1], hmem_t ε hε⟩ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩)) := by
    let F : {s : ℝ // 0 ≤ s} → ℂ := fun t =>
      ⟪osEmbed1975 E (osWordSingle1975 wf), osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 wg))⟫_ℂ
    have hinner_eq (t : {s : ℝ // 0 ≤ s}) :
        F t = E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec t.1) g.1], hmem_t t.1 t.2⟩ := by
      dsimp only [F]
      rw [osTimeT1975_embed]
      simp only [osWordSingle1975, osTimeAlgAct1975_single, osEmbed1975_inner, osInner1975_single_single,
        star_one, one_mul]
      unfold evalOrderedPair
      refine evalS0List_eq_of_len_eq E.S (by simp [osWordReflect, orderedShiftTime, wf, wg]) _ _ _ (hmem_t t.1 t.2) fun i => ?_
      fin_cases i <;> rfl
    have hinner0 : F ⟨0, le_rfl⟩ =
        E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ := by
      have h0 := hinner_eq ⟨0, le_rfl⟩
      rw [h0]; congr 1; apply Subtype.ext
      simp only [show euclidTimeVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec],
        euclidTransTestFn_zero]
    have hlim_sub : Tendsto F (𝓝 ⟨0, le_rfl⟩)
        (𝓝 (E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩)) := by
      rw [← hinner0]
      have h0eq : F ⟨0, le_rfl⟩ = ⟪osEmbed1975 E (osWordSingle1975 wf), osEmbed1975 E (osWordSingle1975 wg)⟫_ℂ := by
        dsimp only [F]; rw [osTimeT1975_zero]
      rw [h0eq]
      exact ((innerSL ℂ (osEmbed1975 E (osWordSingle1975 wf))).continuous.tendsto _).comp
        (osTimeT1975_tendsto_zero E (osEmbed1975 E (osWordSingle1975 wg)))
    have hmk : Tendsto (fun ε : ℝ => (⟨max ε 0, le_max_right ε 0⟩ : {s : ℝ // 0 ≤ s}))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟨0, le_rfl⟩) := by
      rw [tendsto_subtype_rng]
      have hcont : Continuous (fun ε : ℝ => max ε 0) := continuous_id.max continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (hlim_sub.comp hmk).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
    dsimp only [Function.comp_apply]
    have hpair : (⟨max ε 0, le_max_right ε 0⟩ : {s : ℝ // 0 ≤ s}) = ⟨ε, hε.le⟩ :=
      Subtype.ext (max_eq_left hε.le)
    rw [dif_pos hε.le, ← hinner_eq ⟨ε, hε.le⟩]
    exact congrArg F hpair
  have hshift_eq (ε : ℝ) (hε : 0 < ε) :
      E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec ε) g.1], hmem_t ε hε.le⟩ =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε)) := by
    have hm := osWightmanDist_euclid_match_all E 1 ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec ε) g.1] (hsep ε hε)
    rw [osWightmanDist_diffLift] at hm
    rw [hm]
    let e2 : (Fin 2 → Momentum) ≃ᵐ (Momentum × Momentum) :=
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Momentum))
    have hmp2 : MeasurePreserving e2 volume (volume.prod volume) := volume_preserving_piFinTwo _
    have hrew : (∫ x : Fin 2 → Momentum,
        (∏ k : Fin 2, ![thetaTestFn f.1, euclidTransTestFn (euclidTimeVec ε) g.1] k (x k)) *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff 1 x)) =
        ∫ x : Fin 2 → Momentum,
          thetaTestFn f.1 (e2 x).1 * euclidTransTestFn (euclidTimeVec ε) g.1 (e2 x).2 *
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 (e2 x).1 (e2 x).2) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [Fin.prod_univ_two]
      have hw : euclidWickDiff 1 x = euclidWickDiff1 (x 0) (x 1) := by
        ext k μ; fin_cases k; fin_cases μ <;> simp [euclidWickDiff1, euclidWickDiff]
      rw [hw]; rfl
    rw [hrew, hmp2.integral_comp' (g := fun p : Momentum × Momentum =>
      thetaTestFn f.1 p.1 * euclidTransTestFn (euclidTimeVec ε) g.1 p.2 *
        tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 p.2))]
    have hsh : (∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * euclidTransTestFn (euclidTimeVec ε) g.1 p.2 *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 p.2) ∂(volume.prod volume)) =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε)) := by
      let eSh : (Momentum × Momentum) ≃ᵐ (Momentum × Momentum) :=
        (MeasurableEquiv.refl Momentum).prodCongr (MeasurableEquiv.addRight (euclidTimeVec ε))
      have hmpSh : MeasurePreserving eSh (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (euclidTimeVec ε))
      rw [← hmpSh.integral_comp', Measure.volume_eq_prod]
      refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => ?_)
      change thetaTestFn f.1 x * euclidTransTestFn (euclidTimeVec ε) g.1 (y + euclidTimeVec ε) *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 x (y + euclidTimeVec ε)) = _
      rw [euclidTransTestFn_apply, add_sub_cancel_right]
    exact hsh
  obtain ⟨C_tub, P_tub, Q_tub, hCtub_nn, htub_bd⟩ :=
    tubeLaplace_poly_growth (osWightmanDiff4D_forwardConeSupport E 1)
  obtain ⟨C_g, hCg_nn, hCg⟩ := norm_posTestFn_le_pow_time g Q_tub (P_tub + Q_tub + 8)
  have hdom_x : Integrable (fun x : Momentum => (2 + ‖x‖) ^ P_tub * ‖thetaTestFn f.1 x‖) volume := by
    have hbin : (fun x : Momentum => (2 + ‖x‖) ^ P_tub * ‖thetaTestFn f.1 x‖) =
        fun x => ∑ i ∈ Finset.range (P_tub + 1), (P_tub.choose i : ℝ) * (2 : ℝ) ^ (P_tub - i) *
          (‖x‖ ^ i * ‖thetaTestFn f.1 x‖) := funext fun x => by
      rw [add_comm, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hbin]
    refine integrable_finsetSum _ fun i _ => ?_
    have hint1 : Integrable (fun x : Momentum => ‖x‖ ^ i * ‖thetaTestFn f.1 x‖) volume := by
      let e1 : (Fin 1 → Momentum) ≃ᵐ Momentum := MeasurableEquiv.funUnique (Fin 1) Momentum
      have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) Momentum
      have h1 := integrable_pow_mul_pi_schwartz (prodSchwartz fun _ : Fin 1 => thetaTestFn f.1) i
      exact (hmp1.integrable_comp_emb e1.measurableEmbedding).mp (h1.congr (ae_of_all _ fun x => by
        have hnx : ‖x‖ = ‖x 0‖ := le_antisymm
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => by rw [Fin.eq_zero k])
          (norm_le_pi_norm x 0)
        have hps : (prodSchwartz fun _ : Fin 1 => thetaTestFn f.1) x = thetaTestFn f.1 (x 0) := by
          change ∏ k : Fin 1, thetaTestFn f.1 (x k) = _; simp
        simp [e1, hps, hnx]))
    exact hint1.const_mul _
  have hdom_y : Integrable (fun y : Momentum => C_g * ∏ μ : Fin 4, (1 + |y μ|)⁻¹ ^ 2) volume := by
    refine Integrable.const_mul ?_ C_g
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => (1 + |t|)⁻¹ ^ 2) fun _ =>
      integrable_inv_one_add_abs_sq
  have hdom_xy : Integrable (fun p : Momentum × Momentum =>
      C_tub * (((2 + ‖p.1‖) ^ P_tub * ‖thetaTestFn f.1 p.1‖) *
        (C_g * ∏ μ : Fin 4, (1 + |p.2 μ|)⁻¹ ^ 2))) volume := by
    rw [Measure.volume_eq_prod]
    exact (hdom_x.mul_prod hdom_y).const_mul C_tub
  have hrhs_lim : Tendsto (fun ε : ℝ =>
      ∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 p.2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_xy (ae_of_all _ fun ⟨x, y⟩ => ?_)
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
      let U : Set (Momentum × Momentum) := {p | p.1 0 < 0 ∧ 0 < p.2 0}
      have hU_open : IsOpen U :=
        (isOpen_lt ((continuous_apply 0).comp continuous_fst) continuous_const).inter
          (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd))
      have hcont : ContinuousOn (fun p : Momentum × Momentum =>
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε))) U := by
        refine (((thetaTestFn f.1).continuous.comp continuous_fst).mul (g.1.continuous.comp continuous_snd)).continuousOn.mul ?_
        have hmap : Continuous fun p : Momentum × Momentum => euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε) := by
          refine continuous_pi fun k => continuous_pi fun μ => ?_
          fin_cases k; fin_cases μ <;> simp only [euclidWickDiff1, euclidWickDiff] <;> fun_prop
        exact (differentiableOn_tubeLaplace 1 (osWightmanDiff4D E 1)).continuousOn.comp hmap.continuousOn fun p hp =>
          euclidWickDiff1_mem_forwardTube (by simp [euclidTimeVec]; linarith [hp.1, hp.2])
      have hind : (fun p : Momentum × Momentum => thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε))) =
          U.indicator (fun p => thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε))) :=
        funext fun ⟨x, y⟩ => by
          by_cases hp : (x, y) ∈ U
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; by_contra hne
            have hfx : thetaTestFn f.1 x ≠ 0 := fun h0 => hne (by rw [h0, zero_mul, zero_mul])
            have hgy : g.1 y ≠ 0 := fun h0 => hne (by rw [h0, mul_zero, zero_mul])
            apply hp; refine ⟨?_, ?_⟩
            · by_contra hge; push Not at hge
              exact hfx (by rw [thetaTestFn_apply, star_eq_zero]; exact f.2 (timeReflect4D x) (by simp [timeReflect4D]; linarith))
            · by_contra hle; push Not at hle; exact hgy (g.2 y hle)
      rw [hind]; exact (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
        (hcont.aestronglyMeasurable hU_open.measurableSet)
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε => ae_of_all _ fun ⟨x, y⟩ => ?_
      by_cases hp : x 0 < 0 ∧ 0 < y 0
      · have hgap_pos : y 0 < (y + euclidTimeVec ε) 0 - x 0 := by
          change y 0 < y 0 + ε - x 0; linarith [hp.1, hε.1]
        have hz := euclidWickDiff1_mem_forwardTube (x := x) (y := y + euclidTimeVec ε)
          (by change x 0 < y 0 + ε; linarith [hp.1, hp.2, hε.1])
        have h1 := htub_bd _ hz
        have hnorm_z : 1 + ‖euclidWickDiff1 x (y + euclidTimeVec ε)‖ ≤ (2 + ‖x‖) * (1 + ‖y‖) := by
          have hz_le : ‖euclidWickDiff1 x (y + euclidTimeVec ε)‖ ≤ ‖x‖ + ‖y‖ + 1 :=
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
              (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
                fin_cases k
                by_cases hμ : μ = 0
                · subst hμ
                  change ‖I * (((y + euclidTimeVec ε) 0 - x 0 : ℝ) : ℂ)‖ ≤ ‖x‖ + ‖y‖ + 1
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  have he0 : (y + euclidTimeVec ε) 0 = y 0 + ε := by simp [euclidTimeVec]
                  rw [he0]
                  have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
                  have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
                  have htri : |y 0 + ε - x 0| ≤ |y 0| + |ε| + |x 0| := by
                    calc |y 0 + ε - x 0| = |(y 0 + ε) + (-x 0)| := by ring_nf
                      _ ≤ |y 0 + ε| + |-x 0| := abs_add_le _ _
                      _ ≤ (|y 0| + |ε|) + |x 0| := by rw [abs_neg]; linarith [abs_add_le (y 0) ε]
                  rw [abs_of_pos hε.1] at htri; linarith [hε.2]
                · have hval : euclidWickDiff1 x (y + euclidTimeVec ε) 0 μ = (((y + euclidTimeVec ε) μ - x μ : ℝ) : ℂ) := by
                    fin_cases μ
                    · exact absurd rfl hμ
                    all_goals rfl
                  change ‖euclidWickDiff1 x (y + euclidTimeVec ε) 0 μ‖ ≤ ‖x‖ + ‖y‖ + 1
                  rw [hval, Complex.norm_real, Real.norm_eq_abs]
                  have he : (y + euclidTimeVec ε) μ = y μ := by
                    fin_cases μ
                    · exact absurd rfl hμ
                    all_goals simp [euclidTimeVec]
                  rw [he]
                  have htri : |y μ - x μ| ≤ |y μ| + |x μ| := abs_sub _ _
                  have hx : |x μ| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ
                  have hy : |y μ| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y μ
                  linarith
          nlinarith [norm_nonneg x, norm_nonneg y]
        have hmargin_ge : y 0 ≤ configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)) := by
          unfold configConeMargin
          rw [dif_neg (by norm_num : ¬ (1 : ℕ) = 0)]
          refine Finset.le_inf' _ _ fun k _ => ?_
          rw [Fin.eq_zero k]; unfold coneMargin
          have him : imVec (euclidWickDiff1 x (y + euclidTimeVec ε) 0) = ![(y + euclidTimeVec ε) 0 - x 0, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [imVec, euclidWickDiff1, euclidWickDiff]
          rw [him]
          have hsub : ![(y + euclidTimeVec ε) 0 - x 0, 0, 0, 0] 0 -
              Real.sqrt (![(y + euclidTimeVec ε) 0 - x 0, 0, 0, 0] 1 ^ 2 +
                ![(y + euclidTimeVec ε) 0 - x 0, 0, 0, 0] 2 ^ 2 +
                ![(y + euclidTimeVec ε) 0 - x 0, 0, 0, 0] 3 ^ 2) = (y + euclidTimeVec ε) 0 - x 0 := by simp
          rw [hsub]; exact hgap_pos.le
        have hcm_inv_nn : 0 ≤ (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹ :=
          inv_nonneg.mpr (le_trans hp.2.le hmargin_ge)
        have hinv_y : (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub * (y 0) ^ Q_tub ≤
            (1 + ‖y‖) ^ Q_tub := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (mul_nonneg (by linarith) hp.2.le) ?_ Q_tub
          have hinv := inv_anti₀ hp.2 hmargin_ge
          have hy0_le : y 0 ≤ ‖y‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0)
          calc (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) * y 0
              ≤ (1 + (y 0)⁻¹) * y 0 := mul_le_mul_of_nonneg_right (by linarith) hp.2.le
            _ = y 0 + 1 := by field_simp [hp.2.ne']
            _ ≤ 1 + ‖y‖ := by linarith
        have hprod_y : (∏ μ : Fin 4, (1 + |y μ|) ^ 2) ≤ (1 + ‖y‖) ^ 8 := by
          calc ∏ μ : Fin 4, (1 + |y μ|) ^ 2 ≤ ∏ _μ : Fin 4, (1 + ‖y‖) ^ 2 :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                  pow_le_pow_left₀ (by positivity) (by
                    have := norm_le_pi_norm y μ; rw [Real.norm_eq_abs] at this; linarith) 2
            _ = (1 + ‖y‖) ^ 8 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        have hg_bd : ‖g.1 y‖ * ((1 + ‖y‖) ^ P_tub * (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub) ≤
            C_g * ∏ μ : Fin 4, (1 + |y μ|)⁻¹ ^ 2 := by
          have hpos_p : 0 < ∏ μ : Fin 4, (1 + |y μ|) ^ 2 := Finset.prod_pos fun _ _ => by positivity
          have hinv_p : (∏ μ : Fin 4, (1 + |y μ|)⁻¹ ^ 2) = (∏ μ : Fin 4, (1 + |y μ|) ^ 2)⁻¹ := by
            simp only [inv_pow, Finset.prod_inv_distrib]
          rw [hinv_p, ← div_eq_mul_inv, le_div_iff₀ hpos_p]
          have hcomb : (1 + ‖y‖) ^ P_tub * (1 + ‖y‖) ^ Q_tub * ∏ μ : Fin 4, (1 + |y μ|) ^ 2 ≤
              (1 + ‖y‖) ^ (P_tub + Q_tub + 8) := by
            calc (1 + ‖y‖) ^ P_tub * (1 + ‖y‖) ^ Q_tub * ∏ μ : Fin 4, (1 + |y μ|) ^ 2
                ≤ (1 + ‖y‖) ^ P_tub * (1 + ‖y‖) ^ Q_tub * (1 + ‖y‖) ^ 8 :=
                  mul_le_mul_of_nonneg_left hprod_y (by positivity)
              _ = (1 + ‖y‖) ^ (P_tub + Q_tub + 8) := by rw [pow_add, pow_add]
          have hqy := hCg y hp.2
          have hpos_yQ : (0 : ℝ) < (y 0) ^ Q_tub := pow_pos hp.2 Q_tub
          have h1_le : (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub ≤
              (1 + ‖y‖) ^ Q_tub / (y 0) ^ Q_tub := (le_div_iff₀ hpos_yQ).mpr hinv_y
          calc ‖g.1 y‖ * ((1 + ‖y‖) ^ P_tub * (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub) *
                ∏ μ : Fin 4, (1 + |y μ|) ^ 2
              ≤ ‖g.1 y‖ * ((1 + ‖y‖) ^ P_tub * ((1 + ‖y‖) ^ Q_tub / (y 0) ^ Q_tub)) *
                ∏ μ : Fin 4, (1 + |y μ|) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h1_le (by positivity)) (norm_nonneg _)) hpos_p.le
            _ = (((1 + ‖y‖) ^ P_tub * (1 + ‖y‖) ^ Q_tub * ∏ μ : Fin 4, (1 + |y μ|) ^ 2) * ‖g.1 y‖) / (y 0) ^ Q_tub := by ring
            _ ≤ ((1 + ‖y‖) ^ (P_tub + Q_tub + 8) * ‖g.1 y‖) / (y 0) ^ Q_tub :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (norm_nonneg _)) hpos_yQ.le
            _ ≤ (C_g * (y 0) ^ Q_tub) / (y 0) ^ Q_tub := div_le_div_of_nonneg_right hqy hpos_yQ.le
            _ = C_g := mul_div_cancel_right₀ C_g hpos_yQ.ne'
        rw [norm_mul, norm_mul]
        calc ‖thetaTestFn f.1 x‖ * ‖g.1 y‖ *
              ‖tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 x (y + euclidTimeVec ε))‖
            ≤ ‖thetaTestFn f.1 x‖ * ‖g.1 y‖ *
                (C_tub * ((2 + ‖x‖) * (1 + ‖y‖)) ^ P_tub *
                  (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_z P_tub) hCtub_nn)
                (pow_nonneg (by linarith) Q_tub)))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = C_tub * ((2 + ‖x‖) ^ P_tub * ‖thetaTestFn f.1 x‖) *
                (‖g.1 y‖ * ((1 + ‖y‖) ^ P_tub *
                  (1 + (configConeMargin (euclidWickDiff1 x (y + euclidTimeVec ε)))⁻¹) ^ Q_tub)) := by
              rw [mul_pow]; ring
          _ ≤ C_tub * ((2 + ‖x‖) ^ P_tub * ‖thetaTestFn f.1 x‖) * (C_g * ∏ μ : Fin 4, (1 + |y μ|)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hg_bd (by positivity)
          _ = _ := by ring
      · have h0 : thetaTestFn f.1 x * g.1 y = 0 := by
          rw [not_and_or, not_lt, not_lt] at hp
          rcases hp with hx | hy
          · rw [show thetaTestFn f.1 x = 0 from by
              rw [thetaTestFn_apply, star_eq_zero]; exact f.2 (timeReflect4D x) (by simp [timeReflect4D]; linarith), zero_mul]
          · rw [g.2 y hy, mul_zero]
        rw [h0, zero_mul, norm_zero]
        exact mul_nonneg hCtub_nn (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg hCg_nn (Finset.prod_nonneg fun _ _ => by positivity)))
    · by_cases hp : x 0 < 0 ∧ 0 < y 0
      · have hmap : Continuous fun ε : ℝ => euclidWickDiff1 x (y + euclidTimeVec ε) := by
          refine continuous_pi fun k => continuous_pi fun μ => ?_
          fin_cases k; fin_cases μ <;> simp only [euclidWickDiff1, euclidWickDiff, euclidTimeVec] <;> fun_prop
        have h0_mem : euclidWickDiff1 x (y + euclidTimeVec 0) ∈ Spacetime.WightmanTube.ForwardTube 1 :=
          euclidWickDiff1_mem_forwardTube (by simp [euclidTimeVec]; linarith [hp.1, hp.2])
        have hcont_at : ContinuousAt (fun ε : ℝ =>
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 x (y + euclidTimeVec ε))) 0 :=
          ContinuousAt.comp (g := tubeLaplace 1 (osWightmanDiff4D E 1))
            (f := fun ε : ℝ => euclidWickDiff1 x (y + euclidTimeVec ε))
            ((differentiableOn_tubeLaplace 1 (osWightmanDiff4D E 1)).continuousOn.continuousAt
              ((isOpen_forwardTube 1).mem_nhds h0_mem)) hmap.continuousAt
        have heq0 : euclidWickDiff1 x (y + euclidTimeVec 0) = euclidWickDiff1 x y := by
          rw [show euclidTimeVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec], add_zero]
        have ht : Tendsto (fun ε : ℝ =>
            tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 x (y + euclidTimeVec ε)))
            (𝓝[>] (0 : ℝ)) (𝓝 (tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 x (y + euclidTimeVec 0)))) :=
          hcont_at.tendsto.mono_left nhdsWithin_le_nhds
        rw [heq0] at ht
        exact tendsto_const_nhds.mul ht
      · have h0 : thetaTestFn f.1 x * g.1 y = 0 := by
          rw [not_and_or, not_lt, not_lt] at hp
          rcases hp with hx | hy
          · rw [show thetaTestFn f.1 x = 0 from by
              rw [thetaTestFn_apply, star_eq_zero]; exact f.2 (timeReflect4D x) (by simp [timeReflect4D]; linarith), zero_mul]
          · rw [g.2 y hy, mul_zero]
        simp_rw [h0, zero_mul]; exact tendsto_const_nhds
  have hlhs_int : Tendsto (fun ε : ℝ =>
      ∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 (osWightmanDiff4D E 1) (euclidWickDiff1 p.1 (p.2 + euclidTimeVec ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩)) :=
    hlhs_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
      rw [dif_pos hε.le]; exact hshift_eq ε hε)
  exact tendsto_nhds_unique hlhs_int hrhs_lim

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
