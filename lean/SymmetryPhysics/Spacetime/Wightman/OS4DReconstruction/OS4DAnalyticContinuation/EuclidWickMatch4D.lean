/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidCompactMatch4D

/-!
# All-`n` Euclidean-to-Minkowski Wick-Rotation Matching

Upgrades `schwingerDiff4D_eq_integral_tubeLaplace_compact` to exact all-`n` Euclidean–Minkowski
Wick-rotation matching for every `m : ℕ` and every strictly time-separated tuple:

1. `diffMarginal_apply_integral`: pointwise integral representation
   `diffMarginal m Φ ξ = ∫ u : Momentum, Φ ((diffCoordEquiv m).symm (u, ξ))`.
2. `osWightmanDist_euclid_match_all`: for every `m : ℕ` and every strictly time-separated tuple
   `f : Fin (m + 1) → TestFn4D`, `E.S (m + 1) (prodSchwartz f)` equals the Lebesgue integral of
   `(∏ k, f k (x k))` against `tubeLaplace m ((osWightmanDist E (m + 1)).comp (diffLiftCLM m unitGauss4D)) (euclidWickDiff m x)`.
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
open scoped BigOperators Classical

noncomputable section

/-! ### Pointwise Integral Representation of `diffMarginal` -/

/-- Pointwise integral representation of `diffMarginal`:
`diffMarginal m Φ ξ = ∫ u : Momentum, Φ ((diffCoordEquiv m).symm (u, ξ))`. -/
theorem diffMarginal_apply_integral {m : ℕ} (Φ : SchwartzConfig (m + 1)) (ξ : Fin m → Momentum) :
    diffMarginal m Φ ξ = ∫ u : Momentum, Φ ((diffCoordEquiv m).symm (u, ξ)) := by
  have hdom_u : Integrable (fun u : Momentum => ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => (1 + |t|)⁻¹ ^ 2) fun _ =>
      integrable_inv_one_add_abs_sq
  have hbd_u (Ψ : SchwartzConfig (m + 1)) :
      let C_Ψ : ℝ := 256 * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ 8 0 Ψ)
      ∀ u : Momentum, ‖Ψ ((diffCoordEquiv m).symm (u, ξ))‖ ≤ C_Ψ * ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2 := by
    intro C_Ψ u
    set x := (diffCoordEquiv m).symm (u, ξ)
    have hprod_le : (∏ μ : Fin 4, (1 + |u μ|) ^ 2) ≤ (1 + ‖x‖) ^ 8 := by
      have hu_le : ∀ μ : Fin 4, |u μ| ≤ ‖x‖ := fun μ => by
        have h0 : x 0 = u := by
          change u + ∑ j : Fin m, (if j.1 < 0 then ξ j else 0) = u; simp
        simpa [h0, Real.norm_eq_abs] using (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
      calc ∏ μ : Fin 4, (1 + |u μ|) ^ 2
          ≤ ∏ _μ : Fin 4, (1 + ‖x‖) ^ 2 :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
              pow_le_pow_left₀ (by positivity) (by linarith [hu_le μ]) 2
        _ = (1 + ‖x‖) ^ 8 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have h8_le : (1 + ‖x‖) ^ 8 ≤ 256 * (1 + ‖x‖ ^ 8) := by
      by_cases h1 : ‖x‖ ≤ 1
      · have : (1 + ‖x‖) ^ 8 ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        nlinarith [pow_nonneg (norm_nonneg x) 8]
      · push Not at h1
        have : (1 + ‖x‖) ^ 8 ≤ (2 * ‖x‖) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        rw [mul_pow] at this; norm_num at this ⊢; linarith
    have hpos : 0 < ∏ μ : Fin 4, (1 + |u μ|) ^ 2 := Finset.prod_pos fun _ _ => by positivity
    have hinv : (∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) = (∏ μ : Fin 4, (1 + |u μ|) ^ 2)⁻¹ := by
      simp only [inv_pow, Finset.prod_inv_distrib]
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have hs0 : ‖Ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 Ψ := by
      simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Ψ x
    have hs8 : ‖x‖ ^ 8 * ‖Ψ x‖ ≤ SchwartzMap.seminorm ℂ 8 0 Ψ := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 8 0 Ψ x
    calc ‖Ψ x‖ * ∏ μ : Fin 4, (1 + |u μ|) ^ 2
        ≤ ‖Ψ x‖ * (1 + ‖x‖) ^ 8 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ ≤ ‖Ψ x‖ * (256 * (1 + ‖x‖ ^ 8)) := mul_le_mul_of_nonneg_left h8_le (norm_nonneg _)
      _ = 256 * (‖Ψ x‖ + ‖x‖ ^ 8 * ‖Ψ x‖) := by ring
      _ ≤ C_Ψ := by dsimp only [C_Ψ]; linarith
  have hint_u (Ψ : SchwartzConfig (m + 1)) :
      Integrable (fun u : Momentum => Ψ ((diffCoordEquiv m).symm (u, ξ))) volume :=
    (hdom_u.const_mul _).mono'
      (Ψ.continuous.comp ((diffCoordEquiv m).symm.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun u => hbd_u Ψ u)
  let L : SchwartzConfig (m + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ => ∫ u : Momentum, Ψ ((diffCoordEquiv m).symm (u, ξ))
      map_add' := fun Ψ₁ Ψ₂ => integral_add (hint_u Ψ₁) (hint_u Ψ₂)
      map_smul' := fun c Ψ => by simpa using integral_const_mul c fun u => Ψ ((diffCoordEquiv m).symm (u, ξ)) }
  let C_int : ℝ := ∫ u : Momentum, ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2
  have hCint_nn : 0 ≤ C_int := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hL_cont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ) (norm_withSeminorms ℂ ℂ) L fun _ => ?_
    let S2 : Finset (ℕ × ℕ) := {(0, 0), (8, 0)}
    let C_nn : NNReal := ⟨512 * C_int, by positivity⟩
    refine ⟨S2, C_nn, fun Ψ => ?_⟩
    have h0 : SchwartzMap.seminorm ℂ 0 0 Ψ ≤
        (S2.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ :=
      Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)
        (by simp [S2] : (0, 0) ∈ S2)) Ψ
    have h8 : SchwartzMap.seminorm ℂ 8 0 Ψ ≤
        (S2.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ :=
      Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)
        (by simp [S2] : (8, 0) ∈ S2)) Ψ
    have hnorm : ‖L Ψ‖ ≤ 256 * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ 8 0 Ψ) * C_int := by
      change ‖∫ u : Momentum, Ψ ((diffCoordEquiv m).symm (u, ξ))‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hdom_u.const_mul _)
        (ae_of_all _ fun u => hbd_u Ψ u)).trans_eq ?_
      rw [integral_const_mul]
    show ‖L Ψ‖ ≤ (C_nn : ℝ) * (S2.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) Ψ
    have hCeq : (C_nn : ℝ) = 512 * C_int := rfl
    rw [hCeq]
    nlinarith
  let T : SchwartzConfig (m + 1) →L[ℂ] ℂ := ⟨L, hL_cont⟩
  have hT_inv : ∀ (a : Momentum) (Ψ : SchwartzConfig (m + 1)), T (transConfigSchwartz (m + 1) a Ψ) = T Ψ := by
    intro a Ψ
    change (∫ u : Momentum, Ψ ((diffCoordEquiv m).symm (u, ξ) - fun _ => a)) = _
    have hsh : ∀ u : Momentum, (diffCoordEquiv m).symm (u, ξ) - (fun _ => a) = (diffCoordEquiv m).symm (u - a, ξ) :=
      fun u => funext fun k => by change u + _ - a = u - a + _; abel
    simp_rw [hsh]
    exact MeasureTheory.integral_sub_right_eq_self (fun u => Ψ ((diffCoordEquiv m).symm (u, ξ))) a
  have hfact := (translation_invariant_factorization T hT_inv).2.1 Φ
  have hdiff_eval (G : SchwartzConfig m) : T (diffLiftCLM m unitGauss4D G) = G ξ := by
    change ∫ u : Momentum, diffLift m unitGauss4D G ((diffCoordEquiv m).symm (u, ξ)) = G ξ
    have hpt (u : Momentum) : diffLift m unitGauss4D G ((diffCoordEquiv m).symm (u, ξ)) = unitGauss4D u * G ξ := by
      have hr := (diffCoordEquiv m).apply_symm_apply (u, ξ)
      rw [diffLift_apply]
      have h0 : ((diffCoordEquiv m).symm (u, ξ)) 0 = u := congrArg Prod.fst hr
      have h1 : (fun j : Fin m => ((diffCoordEquiv m).symm (u, ξ)) j.succ - ((diffCoordEquiv m).symm (u, ξ)) j.castSucc) = ξ :=
        congrArg Prod.snd hr
      rw [h0, h1]
    simp_rw [hpt]
    rw [integral_mul_const, integral_unitGauss4D, one_mul]
  exact (hfact.trans (hdiff_eval (diffMarginal m Φ))).symm

/-! ### All-`n` Euclidean-to-Minkowski Wick-Rotation Matching -/

private lemma norm_tubeLaplace_euclidWickOfDiff_le (E : OS1975SchwingerSystem4D) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℝ) (P : ℕ), 0 ≤ M ∧ ∀ ξ : Fin m → Momentum, (∀ j : Fin m, δ ≤ ξ j 0) →
      ‖tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)‖ ≤ M * (1 + ‖ξ‖) ^ P := by
  obtain ⟨C_tub, P_tub, Q_tub, hCtub_nn, htub_bd⟩ :=
    tubeLaplace_poly_growth (osWightmanDiff4D_forwardConeSupport E m)
  refine ⟨C_tub * (1 + (min δ 1)⁻¹) ^ Q_tub, P_tub, by positivity, fun ξ hξ => ?_⟩
  have hz := euclidWickOfDiff_mem_forwardTube (fun j => lt_of_lt_of_le hδ (hξ j))
  have h1 := htub_bd _ hz
  have hnorm : ‖euclidWickOfDiff m ξ‖ ≤ ‖ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun μ => by
        fin_cases μ
        · change ‖I * (ξ k 0 : ℂ)‖ ≤ ‖ξ‖
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact (norm_le_pi_norm (ξ k) 0).trans (norm_le_pi_norm ξ k)
        all_goals
          change ‖(ξ k _ : ℂ)‖ ≤ ‖ξ‖
          rw [Complex.norm_real]
          exact (norm_le_pi_norm (ξ k) _).trans (norm_le_pi_norm ξ k)
  have hmargin : min δ 1 ≤ configConeMargin (euclidWickOfDiff m ξ) := by
    unfold configConeMargin
    split_ifs with hm
    · exact min_le_right δ 1
    · refine Finset.le_inf' _ _ fun k _ => ?_
      have him : imVec (euclidWickOfDiff m ξ k) = ![ξ k 0, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [imVec, euclidWickOfDiff]
      unfold coneMargin; rw [him]
      have hpos : 0 < ξ k 0 := lt_of_lt_of_le hδ (hξ k)
      have hsub : ![ξ k 0, 0, 0, 0] 0 -
          Real.sqrt (![ξ k 0, 0, 0, 0] 1 ^ 2 + ![ξ k 0, 0, 0, 0] 2 ^ 2 + ![ξ k 0, 0, 0, 0] 3 ^ 2) = ξ k 0 := by
        simp
      rw [hsub]; exact (min_le_left δ 1).trans (hξ k)
  have hcm_pos : 0 < configConeMargin (euclidWickOfDiff m ξ) :=
    lt_of_lt_of_le (lt_min hδ zero_lt_one) hmargin
  have hinv_le : (configConeMargin (euclidWickOfDiff m ξ))⁻¹ ≤ (min δ 1)⁻¹ :=
    inv_anti₀ (lt_min hδ zero_lt_one) hmargin
  have hcm_inv_nn : 0 ≤ (configConeMargin (euclidWickOfDiff m ξ))⁻¹ := inv_nonneg.mpr hcm_pos.le
  calc ‖tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)‖
      ≤ C_tub * (1 + ‖euclidWickOfDiff m ξ‖) ^ P_tub * (1 + (configConeMargin (euclidWickOfDiff m ξ))⁻¹) ^ Q_tub := h1
    _ ≤ C_tub * (1 + ‖ξ‖) ^ P_tub * (1 + (min δ 1)⁻¹) ^ Q_tub :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P_tub) hCtub_nn)
          (pow_le_pow_left₀ (by linarith) (by linarith) Q_tub) (pow_nonneg (by linarith) Q_tub) (by positivity)
    _ = C_tub * (1 + (min δ 1)⁻¹) ^ Q_tub * (1 + ‖ξ‖) ^ P_tub := by ring

/-- **All-`n` Euclidean-to-Minkowski Wick-Rotation Matching (`osWightmanDist_euclid_match_all`):**
For every `m : ℕ` and every strictly time-separated tuple `f : Fin (m + 1) → TestFn4D`,
`E.S (m + 1) (prodSchwartz f)` equals the Lebesgue integral of `(∏ k, f k (x k))` against
`tubeLaplace m ((osWightmanDist E (m + 1)).comp (diffLiftCLM m unitGauss4D)) (euclidWickDiff m x)`. -/
theorem osWightmanDist_euclid_match_all (E : OS1975SchwingerSystem4D) (m : ℕ)
    (f : Fin (m + 1) → TestFn4D) (hf : IsTimeSeparated f) :
    E.S (m + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
      ∫ x : Fin (m + 1) → Momentum,
        (∏ k : Fin (m + 1), f k (x k)) *
          tubeLaplace m ((osWightmanDist E (m + 1)).comp (diffLiftCLM m unitGauss4D))
            (euclidWickDiff m x) := by
  rw [osWightmanDist_diffLift]
  have hf_mem := prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf
  obtain ⟨δ, hδ, hgap⟩ := hf
  let G : SchwartzConfig m := diffMarginal m (prodSchwartz f)
  have hG_supp : ∀ ξ : Fin m → Momentum, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0 := by
    intro ξ hne j
    rw [show G ξ = ∫ u : Momentum, prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) from
      diffMarginal_apply_integral (prodSchwartz f) ξ] at hne
    by_contra hlt
    apply hne
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    dsimp only [Pi.zero_apply]
    change ∏ k : Fin (m + 1), f k (((diffCoordEquiv m).symm (u, ξ)) k) = 0
    by_contra hprod_ne
    have h1 : f j.castSucc (((diffCoordEquiv m).symm (u, ξ)) j.castSucc) ≠ 0 := fun h0 =>
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j.castSucc) h0)
    have h2 : f j.succ (((diffCoordEquiv m).symm (u, ξ)) j.succ) ≠ 0 := fun h0 =>
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j.succ) h0)
    have hsub : ((diffCoordEquiv m).symm (u, ξ)) j.succ - ((diffCoordEquiv m).symm (u, ξ)) j.castSucc = ξ j :=
      congrFun (congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))) j
    have hge := hgap j _ _ h1 h2
    have hdiff0 : ((diffCoordEquiv m).symm (u, ξ)) j.succ 0 - ((diffCoordEquiv m).symm (u, ξ)) j.castSucc 0 = ξ j 0 :=
      congrFun hsub 0
    rw [hdiff0] at hge
    exact hlt hge
  obtain ⟨M_δ, P_tub, hMδ_nn, htub_le⟩ := norm_tubeLaplace_euclidWickOfDiff_le E m hδ
  have hG_s0 : G ∈ ZeroAtDiffCoincidences m :=
    mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hG_supp ξ hξ j)
  have hS_eq_G : E.S (m + 1) ⟨prodSchwartz f, hf_mem⟩ =
      schwingerDiff4D E m ⟨G, hG_s0⟩ :=
    schwingerDiff4D_diffMarginal E m ⟨prodSchwartz f, hf_mem⟩ hG_s0
  -- Step 1: approximate `G` by `cutBall4D m R * G` and pass to `R → ∞` via DCT.
  have hG_match : schwingerDiff4D E m ⟨G, hG_s0⟩ =
      ∫ ξ : Fin m → Momentum, G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ) := by
    let G_R (R : ℕ) : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) G
    have hGR_supp (R : ℕ) : ∀ ξ, G_R R ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0 := fun ξ hne j =>
      hG_supp ξ (fun h0 => hne (by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul, h0, mul_zero])) j
    have hGR_s0 (R : ℕ) : G_R R ∈ ZeroAtDiffCoincidences m :=
      mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hGR_supp R ξ hξ j)
    have hlim_lhs : Tendsto (fun R : ℕ => schwingerDiff4D E m ⟨G_R R, hGR_s0 R⟩) atTop
        (𝓝 (schwingerDiff4D E m ⟨G, hG_s0⟩)) :=
      ((schwingerDiff4D E m).continuous.tendsto ⟨G, hG_s0⟩).comp
        (tendsto_subtype_rng.mpr (tendsto_cutBall4D_smul m G))
    have hGR_eq (R : ℕ) : schwingerDiff4D E m ⟨G_R R, hGR_s0 R⟩ =
        ∫ ξ : Fin m → Momentum, G_R R ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ) := by
      refine schwingerDiff4D_eq_integral_tubeLaplace_compact E (G_R R) (R := 2 * (2 : ℝ) ^ R) hδ (by positivity)
        (fun ξ hne => ?_) (hGR_supp R)
      by_contra hgt; push Not at hgt
      have hge : 2 * (4 : ℝ) ^ R ≤ normSqConfig4D m ξ := by
        have hsq : ‖ξ‖ ^ 2 ≤ normSqConfig4D m ξ := by
          have hpi : ‖ξ‖ ≤ Real.sqrt (normSqConfig4D m ξ) :=
            (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
              (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
                rw [Real.norm_eq_abs]; refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]; unfold normSqConfig4D
                exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)).trans
                  (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          have h1 := pow_le_pow_left₀ (norm_nonneg ξ) hpi 2
          have hnn : 0 ≤ normSqConfig4D m ξ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rwa [Real.sq_sqrt hnn] at h1
        have h4 : (2 * (2 : ℝ) ^ R) ^ 2 = 4 * (4 : ℝ) ^ R := by
          rw [mul_pow, ← pow_mul, mul_comm R 2, pow_mul]; norm_num
        have hpos : 0 < 2 * (2 : ℝ) ^ R := by positivity
        have hsq_gt : (2 * (2 : ℝ) ^ R) ^ 2 < ‖ξ‖ ^ 2 := by nlinarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) R]
      exact hne (by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul,
          cutBall4D_eq_zero hge, zero_mul])
    have hdom : Integrable (fun ξ : Fin m → Momentum => M_δ * ((1 + ‖ξ‖) ^ P_tub * ‖G ξ‖)) volume := by
      have hbin (ξ : Fin m → Momentum) : (1 + ‖ξ‖) ^ P_tub * ‖G ξ‖ =
          ∑ i ∈ Finset.range (P_tub + 1), (P_tub.choose i : ℝ) * (‖ξ‖ ^ i * ‖G ξ‖) := by
        rw [add_comm, add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; ring
      simp_rw [hbin]
      exact (integrable_finsetSum _ fun i _ => (integrable_pow_mul_pi_schwartz G i).const_mul _).const_mul M_δ
    have hmeas_F (H : SchwartzConfig m) (hH : ∀ ξ, H ξ ≠ 0 → ∀ j, δ ≤ ξ j 0) :
        AEStronglyMeasurable (fun ξ : Fin m → Momentum =>
          H ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)) volume := by
      let S_δ : Set (Fin m → Momentum) := {ξ | ∀ j, δ ≤ ξ j 0}
      have hS_closed : IsClosed S_δ := by
        rw [show S_δ = ⋂ j : Fin m, {ξ | δ ≤ ξ j 0} by ext; simp [S_δ]]
        exact isClosed_iInter fun j =>
          isClosed_le continuous_const ((continuous_apply 0).comp (continuous_apply j))
      have hcont : ContinuousOn (fun ξ : Fin m → Momentum =>
          H ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)) S_δ :=
        H.continuous.continuousOn.mul ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp
          (continuous_euclidWickOfDiff m).continuousOn fun ξ hξ =>
            euclidWickOfDiff_mem_forwardTube fun j => lt_of_lt_of_le hδ (hξ j))
      have hind : (fun ξ => H ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)) =
          S_δ.indicator (fun ξ => H ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)) :=
        funext fun ξ => by
          by_cases hξ : ξ ∈ S_δ
          · rw [Set.indicator_of_mem hξ]
          · rw [Set.indicator_of_notMem hξ]; by_contra hne
            exact hξ (hH ξ fun h0 => hne (by rw [h0, zero_mul]))
      rw [hind]; exact (aestronglyMeasurable_indicator_iff hS_closed.measurableSet).mpr
        (hcont.aestronglyMeasurable hS_closed.measurableSet)
    have hlim_rhs : Tendsto (fun R : ℕ =>
        ∫ ξ : Fin m → Momentum, G_R R ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ))
        atTop (𝓝 (∫ ξ : Fin m → Momentum, G ξ * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence _ (fun R => hmeas_F (G_R R) fun ξ hne j =>
          hG_supp ξ (fun h0 => hne (by
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul, h0, mul_zero])) j)
        hdom (fun R => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
      · by_cases hG0 : G ξ = 0
        · rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul,
            hG0, mul_zero, zero_mul, norm_zero, mul_zero, mul_zero]
        · rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul,
            norm_mul, norm_mul]
          have hcb : ‖cutBall4D m R ξ‖ ≤ 1 := by
            unfold cutBall4D cutBall0; rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
            exact Real.smoothTransition.le_one _
          have htub := htub_le ξ (hG_supp ξ hG0)
          calc ‖cutBall4D m R ξ‖ * ‖G ξ‖ * ‖tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)‖
              ≤ 1 * ‖G ξ‖ * (M_δ * (1 + ‖ξ‖) ^ P_tub) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcb (norm_nonneg _)) htub (norm_nonneg _)
                  (mul_nonneg zero_le_one (norm_nonneg _))
            _ = M_δ * ((1 + ‖ξ‖) ^ P_tub * ‖G ξ‖) := by ring
      · obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, normSqConfig4D m ξ ≤ (4 : ℝ) ^ R₀ := by
          obtain ⟨R₀, hR₀⟩ := exists_nat_gt (normSqConfig4D m ξ)
          have h1 : ∀ k : ℕ, (k : ℝ) ≤ (4 : ℝ) ^ k := fun k => by
            induction k with
            | zero => norm_num
            | succ k ih =>
              push_cast; rw [pow_succ]
              have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              linarith
          exact ⟨R₀, hR₀.le.trans (h1 R₀)⟩
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩)
        have hle : normSqConfig4D m ξ ≤ (4 : ℝ) ^ R := hR₀.trans (pow_le_pow_right₀ (by norm_num) hR)
        dsimp only [G_R]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul,
          cutBall4D_eq_one hle, one_mul]
    exact tendsto_nhds_unique (hlim_lhs.congr fun R => hGR_eq R) hlim_rhs
  -- Step 2: lift the `ξ`-integral back to `x : Fin (m + 1) → Momentum` via `diffCoordEquiv m`.
  rw [hS_eq_G, hG_match]
  let e := (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv.symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_diffCoordEquiv m).symm (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hint_x : Integrable (fun q : Momentum × (Fin m → Momentum) =>
      prodSchwartz f ((diffCoordEquiv m).symm q) *
        tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2)) (volume.prod volume) := by
    let S_δ : Set (Momentum × (Fin m → Momentum)) := {q | ∀ j, δ ≤ q.2 j 0}
    have hS_closed : IsClosed S_δ := by
      rw [show S_δ = ⋂ j : Fin m, {q | δ ≤ q.2 j 0} by ext; simp [S_δ]]
      exact isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply 0).comp ((continuous_apply j).comp continuous_snd))
    have hcont : ContinuousOn (fun q : Momentum × (Fin m → Momentum) =>
        prodSchwartz f ((diffCoordEquiv m).symm q) *
          tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2)) S_δ :=
      ((prodSchwartz f).continuous.comp (diffCoordEquiv m).symm.continuous).continuousOn.mul
        ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp
          ((continuous_euclidWickOfDiff m).comp continuous_snd).continuousOn fun q hq =>
            euclidWickOfDiff_mem_forwardTube fun j => lt_of_lt_of_le hδ (hq j))
    have hmeas : AEStronglyMeasurable (fun q : Momentum × (Fin m → Momentum) =>
        prodSchwartz f ((diffCoordEquiv m).symm q) *
          tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2)) (volume.prod volume) := by
      have hind : (fun q : Momentum × (Fin m → Momentum) =>
          prodSchwartz f ((diffCoordEquiv m).symm q) *
            tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2)) =
          S_δ.indicator (fun q => prodSchwartz f ((diffCoordEquiv m).symm q) *
            tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2)) := funext fun ⟨u, ξ⟩ => by
        by_cases hξ : (u, ξ) ∈ S_δ
        · rw [Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem hξ]; by_contra hne
          have hpne : prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
          apply hξ; intro j; dsimp only
          have hprod : prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) =
              ∏ k : Fin (m + 1), f k (((diffCoordEquiv m).symm (u, ξ)) k) := rfl
          rw [hprod] at hpne
          have h1 : f j.castSucc (((diffCoordEquiv m).symm (u, ξ)) j.castSucc) ≠ 0 := fun h0 =>
            hpne (Finset.prod_eq_zero (Finset.mem_univ j.castSucc) h0)
          have h2 : f j.succ (((diffCoordEquiv m).symm (u, ξ)) j.succ) ≠ 0 := fun h0 =>
            hpne (Finset.prod_eq_zero (Finset.mem_univ j.succ) h0)
          have hsub : ((diffCoordEquiv m).symm (u, ξ)) j.succ 0 - ((diffCoordEquiv m).symm (u, ξ)) j.castSucc 0 = ξ j 0 :=
            congrFun (congrFun (congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))) j) 0
          rw [← hsub]; exact hgap j _ _ h1 h2
      rw [hind]; exact (aestronglyMeasurable_indicator_iff hS_closed.measurableSet).mpr
        (hcont.aestronglyMeasurable hS_closed.measurableSet)
    have hdom_x : Integrable (fun q : Momentum × (Fin m → Momentum) =>
        M_δ * ((1 + ‖(diffCoordEquiv m) ((diffCoordEquiv m).symm q)‖) ^ P_tub *
          ‖prodSchwartz f ((diffCoordEquiv m).symm q)‖)) (volume.prod volume) := by
      change Integrable ((fun x : Fin (m + 1) → Momentum =>
        M_δ * ((1 + ‖diffCoordEquiv m x‖) ^ P_tub * ‖prodSchwartz f x‖)) ∘ e) (volume.prod volume)
      refine (hmp.integrable_comp_emb e.measurableEmbedding).mpr ?_
      have hC_op : ‖(diffCoordEquiv m).toContinuousLinearMap‖ ≤ 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
          refine max_le (norm_le_pi_norm x 0 |>.trans (by linarith [norm_nonneg x])) ?_
          exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
            (norm_sub_le (x j.succ) (x j.castSucc)).trans (by linarith [norm_le_pi_norm x j.succ, norm_le_pi_norm x j.castSucc])
      have hpow : Integrable (fun x : Fin (m + 1) → Momentum =>
          M_δ * ((2 : ℝ) ^ P_tub * ((1 + ‖x‖) ^ P_tub * ‖prodSchwartz f x‖))) volume := by
        have hbin (x : Fin (m + 1) → Momentum) : (1 + ‖x‖) ^ P_tub * ‖prodSchwartz f x‖ =
            ∑ i ∈ Finset.range (P_tub + 1), (P_tub.choose i : ℝ) * (‖x‖ ^ i * ‖prodSchwartz f x‖) := by
          rw [add_comm, add_pow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; ring
        simp_rw [hbin]
        exact ((integrable_finsetSum _ fun i _ =>
          (integrable_pow_mul_pi_schwartz (prodSchwartz f) i).const_mul _).const_mul _).const_mul M_δ
      refine hpow.mono' (((continuous_const.add ((diffCoordEquiv m).continuous.norm)).pow P_tub |>.mul
          (prodSchwartz f).continuous.norm).const_mul M_δ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hMδ_nn (mul_nonneg (by positivity) (norm_nonneg _)))]
      have hle1 : 1 + ‖diffCoordEquiv m x‖ ≤ 2 * (1 + ‖x‖) := by
        have h1 : ‖diffCoordEquiv m x‖ ≤ ‖(diffCoordEquiv m).toContinuousLinearMap‖ * ‖x‖ :=
          (diffCoordEquiv m).toContinuousLinearMap.le_opNorm x
        have h2 := mul_le_mul_of_nonneg_right hC_op (norm_nonneg x)
        linarith
      calc M_δ * ((1 + ‖diffCoordEquiv m x‖) ^ P_tub * ‖prodSchwartz f x‖)
          ≤ M_δ * ((2 * (1 + ‖x‖)) ^ P_tub * ‖prodSchwartz f x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hle1 P_tub) (norm_nonneg _)) hMδ_nn
        _ = _ := by rw [mul_pow]; ring
    refine hdom_x.mono' hmeas (ae_of_all _ fun ⟨u, ξ⟩ => ?_)
    by_cases hp0 : prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) = 0
    · rw [hp0, zero_mul, norm_zero, mul_zero, mul_zero]
    · have hξ : ∀ j, δ ≤ ξ j 0 := fun j => by
        have hprod : prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) =
            ∏ k : Fin (m + 1), f k (((diffCoordEquiv m).symm (u, ξ)) k) := rfl
        rw [hprod] at hp0
        have h1 : f j.castSucc (((diffCoordEquiv m).symm (u, ξ)) j.castSucc) ≠ 0 := fun h0 =>
          hp0 (Finset.prod_eq_zero (Finset.mem_univ j.castSucc) h0)
        have h2 : f j.succ (((diffCoordEquiv m).symm (u, ξ)) j.succ) ≠ 0 := fun h0 =>
          hp0 (Finset.prod_eq_zero (Finset.mem_univ j.succ) h0)
        have hsub : ((diffCoordEquiv m).symm (u, ξ)) j.succ 0 - ((diffCoordEquiv m).symm (u, ξ)) j.castSucc 0 = ξ j 0 :=
          congrFun (congrFun (congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))) j) 0
        rw [← hsub]; exact hgap j _ _ h1 h2
      rw [norm_mul, (diffCoordEquiv m).apply_symm_apply (u, ξ)]
      have hξ_le : ‖ξ‖ ≤ ‖(u, ξ)‖ := le_max_right ‖u‖ ‖ξ‖
      have htub := (htub_le ξ hξ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 1 + ‖(u, ξ)‖) P_tub) hMδ_nn)
      calc ‖prodSchwartz f ((diffCoordEquiv m).symm (u, ξ))‖ *
            ‖tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m ξ)‖
          ≤ ‖prodSchwartz f ((diffCoordEquiv m).symm (u, ξ))‖ * (M_δ * (1 + ‖(u, ξ)‖) ^ P_tub) :=
            mul_le_mul_of_nonneg_left htub (norm_nonneg _)
        _ = _ := by ring
  have hrew_x : (∫ q : Momentum × (Fin m → Momentum),
      (∏ k : Fin (m + 1), f k (e q k)) * tubeLaplace m (osWightmanDiff4D E m) (euclidWickDiff m (e q))
      ∂(volume.prod volume)) =
      ∫ q : Momentum × (Fin m → Momentum),
        prodSchwartz f ((diffCoordEquiv m).symm q) *
          tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m q.2) ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun ⟨u, ξ⟩ => ?_)
    dsimp only
    have he_eq : e (u, ξ) = (diffCoordEquiv m).symm (u, ξ) := rfl
    rw [he_eq, euclidWickDiff_eq_ofDiff]
    have hsnd : (fun k : Fin m => ((diffCoordEquiv m).symm (u, ξ)) k.succ - ((diffCoordEquiv m).symm (u, ξ)) k.castSucc) = ξ :=
      congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))
    rw [hsnd]; rfl
  rw [hrew_x, MeasureTheory.integral_prod_symm _ hint_x]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [integral_mul_const, show G ξ = ∫ u : Momentum, prodSchwartz f ((diffCoordEquiv m).symm (u, ξ)) from
    diffMarginal_apply_integral (prodSchwartz f) ξ]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
