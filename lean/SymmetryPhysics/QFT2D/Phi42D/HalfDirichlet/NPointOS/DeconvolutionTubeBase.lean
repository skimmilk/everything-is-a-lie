/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionConsistency

/-!
# Dyadic Shell Overlap, Exponential Moments, and Entire Shell Terms `uncondTubeTerm`

Provides:
1. Support bounds and the `≤ 3`-overlap bound (`shell_tsupport_overlap_card_le`) for the dyadic
   lightcone partition of unity `shellCut r`.
2. The 1D orthant exponential-moment bound `integrable_orthant_poly_exp_sigma`.
3. Definition of `uncondTubeTerm hm hlam k r` and `uncondTube hm hlam k`, together with entire
   `ℂ`-holomorphy `uncondTubeTerm_differentiable` of every shell term on `Fin k → ℂ × ℂ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Dyadic Shell Support Bounds, Finite Overlap, and 1D Exponential-Moment Bound -/

lemma tsupport_shellCut_sum_le {k r : ℕ} {u : LCIdx k → ℝ} (hu : u ∈ tsupport (shellCut (k := k) r)) :
    ∑ ι : LCIdx k, u ι ≤ 2 * (2 : ℝ) ^ r := by
  have hcl : IsClosed {v : LCIdx k → ℝ | ∑ ι : LCIdx k, v ι ≤ 2 * (2 : ℝ) ^ r} :=
    isClosed_le (continuous_finsetSum Finset.univ fun ι _ => continuous_apply ι) continuous_const
  refine closure_minimal (fun v hv => ?_) hcl hu
  have hsh : dyadicShell1D r (∑ ι : LCIdx k, v ι) ≠ 0 := right_ne_zero_of_mul hv
  by_contra hgt
  exact hsh (dyadicShell1D_eq_zero_of_ge (not_le.mp hgt).le)

lemma tsupport_shellCut_sum_ge {k r : ℕ} (hr : 1 ≤ r) {u : LCIdx k → ℝ}
    (hu : u ∈ tsupport (shellCut (k := k) r)) :
    (2 : ℝ) ^ (r - 1) ≤ ∑ ι : LCIdx k, u ι := by
  have hcl : IsClosed {v : LCIdx k → ℝ | (2 : ℝ) ^ (r - 1) ≤ ∑ ι : LCIdx k, v ι} :=
    isClosed_le continuous_const (continuous_finsetSum Finset.univ fun ι _ => continuous_apply ι)
  refine closure_minimal (fun v hv => ?_) hcl hu
  have hsh : dyadicShell1D r (∑ ι : LCIdx k, v ι) ≠ 0 := right_ne_zero_of_mul hv
  cases r with
  | zero => omega
  | succ r' =>
    by_contra hlt
    have hle : ∑ ι : LCIdx k, v ι ≤ (2 : ℝ) ^ r' := (not_le.mp hlt).le
    have h1 : dyadicCutoff ((∑ ι : LCIdx k, v ι) / (2 : ℝ) ^ (r' + 1)) = 1 :=
      dyadicCutoff_eq_one ((div_le_one (by positivity)).mpr
        (hle.trans (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r'])))
    have h2 : dyadicCutoff ((∑ ι : LCIdx k, v ι) / (2 : ℝ) ^ r') = 1 :=
      dyadicCutoff_eq_one ((div_le_one (by positivity)).mpr hle)
    exact hsh (by simp [dyadicShell1D, h1, h2])

lemma inv_shellEps_le_of_mem_tsupport {k r : ℕ} {u : LCIdx k → ℝ}
    (hu_nn : ∀ ι, 0 ≤ u ι) (hu : u ∈ tsupport (shellCut (k := k) r)) :
    (shellEps k r)⁻¹ ≤ (128 + 64 * (k : ℝ)) * (1 + ∑ ι : LCIdx k, u ι) := by
  have hsum_nn : 0 ≤ ∑ ι : LCIdx k, u ι := Finset.sum_nonneg fun ι _ => hu_nn ι
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold shellEps; rw [inv_inv, pow_add]
  rcases eq_or_ne r 0 with rfl | hr0
  · norm_num; nlinarith
  · have hge := tsupport_shellCut_sum_ge (Nat.one_le_iff_ne_zero.mpr hr0) hu
    have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      cases r with
      | zero => exact absurd rfl hr0
      | succ r' => rw [Nat.succ_sub_one, pow_succ]; ring
    rw [h2r]; nlinarith

lemma one_add_sum_le_prod_one_add_univ {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    1 + ∑ i : ι, u i ≤ ∏ i : ι, (1 + u i) := by
  suffices ∀ s : Finset ι, 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ => hu i
    nlinarith [hu a]

lemma shell_tsupport_overlap_card_le {k : ℕ} {u : LCIdx k → ℝ} (S : Finset ℕ)
    (hS : ∀ r ∈ S, u ∈ tsupport (shellCut (k := k) r)) :
    S.card ≤ 3 := by
  by_cases hne : S.Nonempty
  · let r₀ : ℕ := S.min' hne
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc r₀ (r₀ + 2) := fun r hr => by
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le S r hr, ?_⟩
      by_contra hgt
      have hge3 : r₀ + 3 ≤ r := by omega
      have h1 := tsupport_shellCut_sum_le (hS r₀ hr₀_mem)
      have h2 := tsupport_shellCut_sum_ge (by omega : 1 ≤ r) (hS r hr)
      have hpow : (2 : ℝ) ^ (r₀ + 2) ≤ (2 : ℝ) ^ (r - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h21 : 2 * (2 : ℝ) ^ r₀ < (2 : ℝ) ^ (r₀ + 2) := by
        rw [pow_add]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r₀]
      linarith
    calc S.card ≤ (Finset.Icc r₀ (r₀ + 2)).card := Finset.card_le_card hsub
      _ = 3 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma integrable_orthant_poly_exp_sigma (L : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => if 0 ≤ t then (1 + t) ^ L * Real.exp (-σ * t) else 0) volume ∧
    (∫ t : ℝ, (if 0 ≤ t then (1 + t) ^ L * Real.exp (-σ * t) else 0)) ≤
      (2 : ℝ) ^ (2 * L + 1) * (1 + (L.factorial : ℝ)) * (1 + σ⁻¹) ^ (L + 1) := by
  let A : ℝ := (2 : ℝ) ^ L * (1 + (L.factorial : ℝ) / (σ / 2) ^ L)
  have hσ2 : 0 < σ / 2 := half_pos hσ
  have hpos_dom : IntegrableOn (fun t : ℝ => A * Real.exp (-(σ / 2) * t)) (Set.Ici 0) volume :=
    IntegrableOn.congr_set_ae ((integrableOn_exp_mul_Ioi (by linarith : -(σ / 2) < 0) 0).const_mul A)
      Ioi_ae_eq_Ici.symm
  have hle_pt (t : ℝ) (ht : 0 ≤ t) :
      (1 + t) ^ L * Real.exp (-σ * t) ≤ A * Real.exp (-(σ / 2) * t) := by
    have hpow : (1 + t) ^ L ≤ (2 : ℝ) ^ L * (1 + t ^ L) := by
      rcases le_total t 1 with h | h
      · have : (1 + t) ^ L ≤ (2 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) _
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * t ^ L by positivity]
      · have : (1 + t) ^ L ≤ (2 * t) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
    have hfac : t ^ L * Real.exp (-(σ / 2) * t) ≤ (L.factorial : ℝ) / (σ / 2) ^ L := by
      have h1 := Real.pow_div_factorial_le_exp ((σ / 2) * t) (by positivity) L
      have h2 : t ^ L ≤ (L.factorial : ℝ) / (σ / 2) ^ L * Real.exp ((σ / 2) * t) := by
        calc t ^ L = (L.factorial : ℝ) / (σ / 2) ^ L * (((σ / 2) * t) ^ L / (L.factorial : ℝ)) := by
              rw [mul_pow]; field_simp [hσ2.ne', (Nat.cast_pos.mpr (Nat.factorial_pos L)).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(σ / 2) * t)).le
      rw [mul_assoc, ← Real.exp_add, show (σ / 2) * t + -(σ / 2) * t = 0 by ring, Real.exp_zero, mul_one] at hmul
      exact hmul
    have hsplit : Real.exp (-σ * t) = Real.exp (-(σ / 2) * t) * Real.exp (-(σ / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(σ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hsplit]
    calc (1 + t) ^ L * (Real.exp (-(σ / 2) * t) * Real.exp (-(σ / 2) * t))
        ≤ ((2 : ℝ) ^ L * (1 + t ^ L)) * (Real.exp (-(σ / 2) * t) * Real.exp (-(σ / 2) * t)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ L * (Real.exp (-(σ / 2) * t) + t ^ L * Real.exp (-(σ / 2) * t)) * Real.exp (-(σ / 2) * t) := by ring
      _ ≤ A * Real.exp (-(σ / 2) * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.exp_pos _).le
  have hpos_int : IntegrableOn (fun t : ℝ => (1 + t) ^ L * Real.exp (-σ * t)) (Set.Ici 0) volume :=
    hpos_dom.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht => by
      rw [Real.norm_of_nonneg (by have : 0 ≤ t := ht; positivity)]; exact hle_pt t ht))
  have hint : Integrable (fun t : ℝ => if 0 ≤ t then (1 + t) ^ L * Real.exp (-σ * t) else 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici] at hpos_int
    exact hpos_int.congr (ae_of_all _ fun t => by by_cases ht : 0 ≤ t <;> simp [ht])
  refine ⟨hint, ?_⟩
  have hind_eq : (∫ t : ℝ, (if 0 ≤ t then (1 + t) ^ L * Real.exp (-σ * t) else 0)) =
      ∫ t in Set.Ici (0 : ℝ), (1 + t) ^ L * Real.exp (-σ * t) := by
    rw [← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (ae_of_all _ fun t => by by_cases ht : 0 ≤ t <;> simp [ht])
  rw [hind_eq]
  have hdom_eval : (∫ t in Set.Ici (0 : ℝ), A * Real.exp (-(σ / 2) * t)) = A * (2 * σ⁻¹) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(σ / 2) < 0) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hσ.ne']
  have hle_int : (∫ t in Set.Ici (0 : ℝ), (1 + t) ^ L * Real.exp (-σ * t)) ≤ A * (2 * σ⁻¹) := by
    rw [← hdom_eval]
    exact setIntegral_mono_on hpos_int hpos_dom measurableSet_Ici fun t ht => hle_pt t ht
  refine hle_int.trans ?_
  have hinv_pow : (σ / 2) ^ L = σ ^ L / (2 : ℝ) ^ L := div_pow σ 2 L
  have hA_le : A ≤ (2 : ℝ) ^ (2 * L) * (1 + (L.factorial : ℝ)) * (1 + σ⁻¹) ^ L := by
    have h1 : (L.factorial : ℝ) / (σ / 2) ^ L = (2 : ℝ) ^ L * (L.factorial : ℝ) * (σ⁻¹) ^ L := by
      rw [hinv_pow, inv_pow]; field_simp [hσ.ne']
    have hσ_le : (σ⁻¹) ^ L ≤ (1 + σ⁻¹) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ L * (1 + σ⁻¹) ^ L :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [inv_pos.mpr hσ]))
    dsimp only [A]; rw [h1]
    have h2L : (2 : ℝ) ^ (2 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ L := by rw [← pow_add, two_mul]
    rw [h2L]
    have hfac_le : (2 : ℝ) ^ L * (L.factorial : ℝ) * (σ⁻¹) ^ L ≤ (2 : ℝ) ^ L * (L.factorial : ℝ) * (1 + σ⁻¹) ^ L :=
      mul_le_mul_of_nonneg_left hσ_le (by positivity)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) L, Nat.cast_nonneg (α := ℝ) L.factorial]
  have hσ_inv_le : σ⁻¹ ≤ 1 + σ⁻¹ := by linarith
  calc A * (2 * σ⁻¹)
      ≤ ((2 : ℝ) ^ (2 * L) * (1 + (L.factorial : ℝ)) * (1 + σ⁻¹) ^ L) * (2 * (1 + σ⁻¹)) :=
        mul_le_mul hA_le (by linarith) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (2 * L + 1) * (1 + (L.factorial : ℝ)) * (1 + σ⁻¹) ^ (L + 1) := by
        rw [pow_succ, pow_succ]; ring

/-! ### 2. `uncondTubeTerm`, Entire Holomorphy, and `uncondTube` -/

section UncondTubeDef

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- The `r`-th dyadic shell contribution to the deconvolved `(k + 1)`-point holomorphic tube function. -/
def uncondTubeTerm (k r : ℕ) (ζ : Fin k → ℂ × ℂ) : ℂ :=
  (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
    ∫ u : LCIdx k → ℝ,
      regTubeInvLaplace hm hlam k (shellEps_pos k r) u *
        lcDiagDeriv (regTubeBoundP hm hlam k + 2) (shellKernel k r (tubeToLC ζ)) u

/-- Unconditional deconvolved `(k + 1)`-point holomorphic tube function on `ForwardTube2D k`. -/
def uncondTube (k : ℕ) (ζ : Fin k → ℂ × ℂ) : ℂ :=
  ∑' r : ℕ, uncondTubeTerm hm hlam k r ζ

private lemma differentiable_integral_compact_tubeExp {k : ℕ} {W : (LCIdx k → ℝ) → ℂ}
    (hWc : Continuous W) (hWs : HasCompactSupport W) :
    Differentiable ℂ (fun ζ : Fin k → ℂ × ℂ =>
      ∫ u : LCIdx k → ℝ, W u * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ))) := fun ζ₀ => by
  let L_u (u : LCIdx k → ℝ) : (Fin k → ℂ × ℂ) →L[ℂ] ℂ :=
    -∑ ι : LCIdx k, (u ι : ℂ) •
      (match ι.2 with
       | false => ((2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) ι.1)) -
                  ((2 : ℂ)⁻¹ * I) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) ι.1))
       | true => ((2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) ι.1)) +
                 ((2 : ℂ)⁻¹ * I) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) ι.1)))
  have hLu_apply (u : LCIdx k → ℝ) (ζ : Fin k → ℂ × ℂ) :
      L_u u ζ = -∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ) := by
    simp only [L_u, FunLike.coe_neg, FunLike.coe_sum, Pi.neg_apply, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun ι _ => ?_
    rcases ι with ⟨j, b⟩
    cases b
    · change (u (j, false) : ℂ) * ((2 : ℂ)⁻¹ * (ζ j).1 - (2 : ℂ)⁻¹ * I * (ζ j).2) = _
      simp only [tubeToLC, Bool.false_eq_true, ↓reduceIte]; ring
    · change (u (j, true) : ℂ) * ((2 : ℂ)⁻¹ * (ζ j).1 + (2 : ℂ)⁻¹ * I * (ζ j).2) = _
      simp only [tubeToLC, ↓reduceIte]; ring
  let F : (Fin k → ℂ × ℂ) → (LCIdx k → ℝ) → ℂ := fun ζ u =>
    W u * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ))
  let F' : (Fin k → ℂ × ℂ) → (LCIdx k → ℝ) → (Fin k → ℂ × ℂ) →L[ℂ] ℂ := fun ζ u =>
    (W u * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ))) • L_u u
  have hLu_cont : Continuous L_u :=
    (continuous_finsetSum Finset.univ fun ι _ =>
      (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const).neg
  have hdiff (u : LCIdx k → ℝ) (ζ : Fin k → ℂ × ℂ) : HasFDerivAt (fun η => F η u) (F' ζ u) ζ := by
    have hexp : HasFDerivAt (fun η => Complex.exp (L_u u η))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L_u u ζ))).comp (L_u u)) ζ :=
      (Complex.hasDerivAt_exp (L_u u ζ)).hasFDerivAt.comp ζ (L_u u).hasFDerivAt
    have hfeq : (fun η => F η u) = fun η => W u * Complex.exp (L_u u η) := funext fun η => by simp [F, hLu_apply]
    rw [hfeq]
    refine (hexp.const_mul (W u)).congr_fderiv ?_
    ext v
    change W u * (L_u u v * Complex.exp (L_u u ζ)) = (W u * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ))) * L_u u v
    rw [hLu_apply u ζ]; ring
  let K : Set (LCIdx k → ℝ) := tsupport W
  have hK : IsCompact K := hWs
  have hF'_cont : Continuous (fun p : (LCIdx k → ℝ) × (Fin k → ℂ × ℂ) => ‖F' p.2 p.1‖) := by
    have h1 : Continuous (fun p : (LCIdx k → ℝ) × (Fin k → ℂ × ℂ) =>
        W p.1 * Complex.exp (-∑ ι : LCIdx k, tubeToLC p.2 ι * (p.1 ι : ℂ))) :=
      (hWc.comp continuous_fst).mul (Complex.continuous_exp.comp
        (continuous_finsetSum Finset.univ fun ι _ =>
          (((differentiable_tubeToLC k).continuous.comp continuous_snd |> fun h =>
            (continuous_apply ι).comp h)).mul
          (Complex.continuous_ofReal.comp ((continuous_apply ι).comp continuous_fst))).neg)
    exact (h1.smul (hLu_cont.comp continuous_fst)).norm
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall ζ₀ 1)).exists_bound_of_continuousOn hF'_cont.continuousOn
  let bound : (LCIdx k → ℝ) → ℝ := K.indicator fun _ => max M 0
  have hbd_int : Integrable bound volume :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
  have hF_int (ζ : Fin k → ℂ × ℂ) : Integrable (F ζ) volume :=
    (hWc.mul (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ι))).neg)).integrable_of_hasCompactSupport
      hWs.mul_right
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) volume :=
    ((hWc.mul (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ι))).neg)).smul hLu_cont).aestronglyMeasurable
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (s := Metric.ball ζ₀ 1) (hs := Metric.ball_mem_nhds ζ₀ zero_lt_one)
    (Eventually.of_forall fun ζ => (hF_int ζ).aestronglyMeasurable)
    (hF_int ζ₀) hF'_meas
    (ae_of_all _ fun u ζ hζ => by
      dsimp only [bound]
      by_cases hu : u ∈ K
      · rw [Set.indicator_of_mem hu]
        have hle := hM (u, ζ) ⟨hu, Metric.ball_subset_closedBall hζ⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
        exact hle.trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hu]
        have hW0 : W u = 0 := image_eq_zero_of_notMem_tsupport hu
        have hF'0 : F' ζ u = 0 := by ext v; simp [F', hW0]
        rw [hF'0, norm_zero])
    hbd_int (ae_of_all _ fun u ζ _ => hdiff u ζ)).differentiableAt

/-- Every shell term `uncondTubeTerm hm hlam k r` is entire on `Fin k → ℂ × ℂ`. -/
theorem uncondTubeTerm_differentiable (k r : ℕ) :
    Differentiable ℂ (uncondTubeTerm hm hlam k r) := by
  let d := regTubeBoundP hm hlam k + 2
  let S := Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1))
  have hW_c (β : LCIdx k → ℕ) : Continuous (fun u : LCIdx k → ℝ =>
      regTubeInvLaplace hm hlam k (shellEps_pos k r) u * lcMultiDeriv β (shellWeight k r) u) :=
    (regTubeInvLaplace_continuous hm hlam k (shellEps_pos k r) (shellEps_le_one k r)).mul
      (continuousOn_univ.mp
        (lcMultiDeriv_contDiffOn β isOpen_univ (shellWeight_contDiff k r).contDiffOn).continuousOn)
  have hW_s (β : LCIdx k → ℕ) : HasCompactSupport (fun u : LCIdx k → ℝ =>
      regTubeInvLaplace hm hlam k (shellEps_pos k r) u * lcMultiDeriv β (shellWeight k r) u) :=
    HasCompactSupport.of_support_subset_isCompact (shellCut_hasCompactSupport k r) fun u hu => by
      by_contra hnot
      have hopen : IsOpen (tsupport (shellCut (k := k) r))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev : shellWeight k r =ᶠ[𝓝 u] (0 : (LCIdx k → ℝ) → ℂ) := by
        filter_upwards [hopen.mem_nhds hnot] with v hv
        simp [shellWeight, image_eq_zero_of_notMem_tsupport hv]
      have h0 : lcMultiDeriv β (shellWeight k r) u = 0 := by
        rw [lcMultiDeriv_congr_of_eventuallyEq β hev, lcMultiDeriv, listMultiDeriv_zero]; rfl
      exact hu (by simp [h0])
  have hform : uncondTubeTerm hm hlam k r = fun ζ =>
      (4 : ℂ) ^ (k * d) * ∑ β ∈ S,
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) * ∏ ι : LCIdx k, (-tubeToLC ζ ι) ^ (d - β ι)) *
          ∫ u : LCIdx k → ℝ,
            (regTubeInvLaplace hm hlam k (shellEps_pos k r) u * lcMultiDeriv β (shellWeight k r) u) *
              Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ)) := by
    funext ζ; unfold uncondTubeTerm; congr 1
    have hint_β (β : LCIdx k → ℕ) : Integrable (fun u : LCIdx k → ℝ =>
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) * ∏ ι : LCIdx k, (-tubeToLC ζ ι) ^ (d - β ι)) *
          ((regTubeInvLaplace hm hlam k (shellEps_pos k r) u * lcMultiDeriv β (shellWeight k r) u) *
            Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ)))) volume :=
      (((hW_c β).mul (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ι))).neg)).integrable_of_hasCompactSupport
        (hW_s β).mul_right).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum S fun β _ => hint_β β]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only; rw [lcDiagDeriv_shellKernel_eq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [hform]
  refine Differentiable.const_mul (Differentiable.fun_sum fun β _ => ?_) _
  have hprod_diff : Differentiable ℂ (fun ζ : Fin k → ℂ × ℂ => ∏ ι : LCIdx k, (-tubeToLC ζ ι) ^ (d - β ι)) := by
    suffices ∀ t : Finset (LCIdx k), Differentiable ℂ (fun ζ : Fin k → ℂ × ℂ => ∏ ι ∈ t, (-tubeToLC ζ ι) ^ (d - β ι)) from
      this Finset.univ
    intro t; induction t using Finset.induction with
    | empty => simp [differentiable_const]
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((((differentiable_apply a).comp (differentiable_tubeToLC k)).neg).pow _).mul ih
  exact (Differentiable.const_mul hprod_diff _).mul (differentiable_integral_compact_tubeExp (hW_c β) (hW_s β))

end UncondTubeDef

end

end SymmetryPhysics.QFT2D.Phi42D
