/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeChessboard2D

/-!
# Volume-Uniform Single-Site Moment and Barrier Estimates at `θ = π`

Combines the 2D single-site chessboard inequality (`latCosine_chessboard_site`) with the 1D
Laplace, barrier, and well estimates (`LatticeLaplaceBounds`) to establish:

1. **Generic single-site chessboard bound (`latCosine_single_site_chessboard_le`).**
2. **Volume-, `κ`-, and `μ`-independent exponential-tilt and even-moment bounds
   (`latCosine_exp_tilt_bound`, `latCosine_site_even_moment_le`):**
   `∫ (φ p)^{2m} ∂P ≤ (4 / m_γ²)^m * m! * (laplaceConst (m_γ / √2) β / wellLowerConst m_γ β)`.
3. **Volume-uniform barrier probability bound (`latCosine_barrier_prob_le`):**
   `P.real {φ | |φ p| ≤ π / (2 β)} ≤ (π / wellLowerConst m_γ β) * √μ * exp(-μ)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Exact product of 1D integrals on `LatField N`. -/
private lemma integral_fintype_prod_lat {N : ℕ} (f : ℝ → ℝ) :
    ∫ φ : LatField N, (∏ x : Lat2D N, f (φ x)) = (∫ t : ℝ, f t) ^ Fintype.card (Lat2D N) := by
  have hfin : ∀ (n : ℕ), ∫ v : Fin n → ℝ, (∏ i : Fin n, f (v i)) = (∫ t : ℝ, f t) ^ n := by
    intro n; induction n with
    | zero =>
      simp [Measure.real_def, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl]
    | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
      rw [← hmp.symm.integral_comp' (f := e.symm)]
      have hrew : (fun p : ℝ × (Fin n → ℝ) => ∏ i : Fin (n + 1), f (e.symm p i)) =
          fun p => f p.1 * ∏ j : Fin n, f (p.2 j) := funext fun ⟨s, v⟩ => by
        rw [Fin.prod_univ_succ]; simp [e]
      rw [hrew, integral_prod_mul (f := f) (g := fun v : Fin n → ℝ => ∏ j : Fin n, f (v j)), ih, pow_succ']
  let eqv := Fintype.equivFin (Lat2D N)
  let E : LatField N ≃ᵐ (Fin (Fintype.card (Lat2D N)) → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqv
  have hmp : MeasurePreserving E volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqv
  rw [← hmp.symm.integral_comp' (f := E.symm)]
  have hrew : (fun v : Fin (Fintype.card (Lat2D N)) → ℝ => ∏ x : Lat2D N, f (E.symm v x)) =
      fun v => ∏ i : Fin (Fintype.card (Lat2D N)), f (v i) := funext fun v =>
    Fintype.prod_equiv eqv _ _ fun x => by simp [E, MeasurableEquiv.piCongrLeft]
  rw [hrew, hfin]

/-- Generic 2D single-site chessboard bound for any bounded nonnegative measurable `u : ℝ → ℝ`:
`∫ u (φ p) ∂P ≤ (∫ u(t) exp(-U(t)) dt) / (wellLowerConst m_γ β / (β √μ))`. -/
theorem latCosine_single_site_chessboard_le {h : ℕ} (hh : 1 ≤ h) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (2 * h)) (u : ℝ → ℝ) (hu_meas : Measurable u) (hu_nn : ∀ t, 0 ≤ u t)
    (hu_bd : ∃ C, ∀ t, u t ≤ C)
    (hu_int : Integrable (fun t : ℝ => u t * Real.exp (-shiftedCosPot m_γ μ β t)) volume) :
    ∫ φ : LatField (2 * h), u (φ p) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi ≤
      (∫ t : ℝ, u t * Real.exp (-shiftedCosPot m_γ μ β t)) /
        (wellLowerConst m_γ β / (β * Real.sqrt μ)) := by
  have hμ_pos : 0 < μ := by linarith
  have hZ := latCosineZ_pos (2 * h) hκ hm μ β Real.pi
  let M : ℕ := (2 * h) * (2 * h)
  have hM_card : Fintype.card (Lat2D (2 * h)) = M := by simp [Lat2D, M]
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let g : Lat2D (2 * h) → ℝ → ℝ := fun x t => if x = p then u t else 1
  have hcb := latCosine_chessboard_site hh hκ hm μ β Real.pi g
    (fun x => by dsimp [g]; split_ifs <;> [exact hu_meas; exact measurable_const])
    (fun x t => by dsimp [g]; split_ifs <;> [exact hu_nn t; exact zero_le_one])
    (fun x => by dsimp [g]; split_ifs; exact hu_bd; exact ⟨1, fun _ => le_rfl⟩)
  have hlhs_eq : (∫ φ : LatField (2 * h), (∏ x : Lat2D (2 * h), g x (φ x)) * latCosineWeight κ m_γ μ β Real.pi φ) =
      ∫ φ : LatField (2 * h), u (φ p) * latCosineWeight κ m_γ μ β Real.pi φ :=
    integral_congr_ae (Eventually.of_forall fun φ => by
      dsimp only; congr 1; rw [Finset.prod_eq_single p]
      · simp [g]
      · intro x _ hxp; simp [g, hxp]
      · intro h; exact absurd (Finset.mem_univ p) h)
  have hrhs_eq : (∏ x : Lat2D (2 * h), ∫ φ : LatField (2 * h),
        (∏ y : Lat2D (2 * h), g x (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) =
      (∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) *
        (latCosineZ (2 * h) κ m_γ μ β Real.pi) ^ (M - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun φ => by simp [g])
    · have hrest : ∀ x ∈ Finset.univ.erase p,
          (∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), g x (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) =
          latCosineZ (2 * h) κ m_γ μ β Real.pi := fun x hx => by
        have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
        simp [g, hxp, latCosineZ]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, hM_card]
  rw [hlhs_eq, hrhs_eq] at hcb
  have hall_le : Real.exp (-((M : ℝ) * μ)) *
        (∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) ≤
      (∫ t : ℝ, u t * Real.exp (-shiftedCosPot m_γ μ β t)) ^ M := by
    rw [← integral_const_mul, ← hM_card, ← integral_fintype_prod_lat]
    obtain ⟨C, hC⟩ := hu_bd
    have hC_nn : 0 ≤ C := (hu_nn 0).trans (hC 0)
    have hlhs_int : Integrable (fun φ : LatField (2 * h) =>
        Real.exp (-((Fintype.card (Lat2D (2 * h)) : ℝ) * μ)) *
          ((∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ)) volume := by
      refine (((integrable_latCosineWeight (N := 2 * h) hκ hm μ β Real.pi).const_mul (C ^ M)).const_mul
          (Real.exp (-((Fintype.card (Lat2D (2 * h)) : ℝ) * μ)))).mono' ?_
        (Eventually.of_forall fun φ => ?_)
      · exact (measurable_const.mul ((Finset.measurable_prod _ fun y _ => hu_meas.comp (measurable_pi_apply y)).mul
          (continuous_latCosineWeight _ _ _ _ _).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Finset.prod_nonneg fun _ _ => hu_nn _) (latCosineWeight_pos _ _ _ _ _ _).le))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hpr : ∏ y : Lat2D (2 * h), u (φ y) ≤ C ^ M := by
          rw [← hM_card]; exact (Finset.prod_le_prod (fun _ _ => hu_nn _) (fun _ _ => hC _)).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ])
        exact (mul_le_mul_of_nonneg_right hpr (latCosineWeight_pos _ _ _ _ _ _).le).trans_eq (by ring)
    have hrhs_int : Integrable (fun φ : LatField (2 * h) =>
        ∏ x : Lat2D (2 * h), (u (φ x) * Real.exp (-shiftedCosPot m_γ μ β (φ x)))) volume :=
      integrable_fintype_prod_real (fun _ t => u t * Real.exp (-shiftedCosPot m_γ μ β t)) (fun _ => hu_int)
    refine integral_mono hlhs_int hrhs_int fun φ => ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hwt : Real.exp (-((Fintype.card (Lat2D (2 * h)) : ℝ) * μ)) * latCosineWeight κ m_γ μ β Real.pi φ ≤
        Real.exp (∑ x : Lat2D (2 * h), -shiftedCosPot m_γ μ β (φ x)) := by
      unfold latCosineWeight latCosineAction; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hkin := latKinAction_nonneg hκ φ
      have hsum : ∑ x : Lat2D (2 * h), -shiftedCosPot m_γ μ β (φ x) =
          -(∑ x : Lat2D (2 * h), cosineSitePot m_γ μ β Real.pi (φ x)) - (Fintype.card (Lat2D (2 * h)) : ℝ) * μ := by
        simp_rw [shiftedCosPot_eq, neg_add]; rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left (a := ∏ y : Lat2D (2 * h), u (φ y)) hwt
      (Finset.prod_nonneg fun y _ => hu_nn (φ y))
    linarith [show Real.exp (-((Fintype.card (Lat2D (2 * h)) : ℝ) * μ)) *
        ((∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) =
      (∏ y : Lat2D (2 * h), u (φ y)) *
        (Real.exp (-((Fintype.card (Lat2D (2 * h)) : ℝ) * μ)) * latCosineWeight κ m_γ μ β Real.pi φ) by ring]
  have hP_eq : ∫ φ : LatField (2 * h), u (φ p) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi =
      (∫ φ : LatField (2 * h), u (φ p) * latCosineWeight κ m_γ μ β Real.pi φ) / latCosineZ (2 * h) κ m_γ μ β Real.pi := by
    unfold latCosineMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (((continuous_latCosineWeight _ _ _ _ _).div_const _).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun φ : LatField (2 * h) => (ENNReal.ofReal (latCosineWeight κ m_γ μ β Real.pi φ /
          latCosineZ (2 * h) κ m_γ μ β Real.pi)).toReal • u (φ p)) =
        fun φ => (u (φ p) * latCosineWeight κ m_γ μ β Real.pi φ) / latCosineZ (2 * h) κ m_γ μ β Real.pi :=
      funext fun φ => by
        rw [ENNReal.toReal_ofReal (div_nonneg (latCosineWeight_pos _ _ _ _ _ _).le hZ.le), smul_eq_mul]; ring
    rw [heq, integral_div]
  rw [hP_eq]
  have hZ_low := latCosineZ_shifted_ge (2 * h) hκ hm hβ hμ1 hμκ
  rw [hM_card] at hZ_low
  have hpow_le : ((∫ φ : LatField (2 * h), u (φ p) * latCosineWeight κ m_γ μ β Real.pi φ) /
        latCosineZ (2 * h) κ m_γ μ β Real.pi) ^ M ≤
      ((∫ t : ℝ, u t * Real.exp (-shiftedCosPot m_γ μ β t)) /
        (wellLowerConst m_γ β / (β * Real.sqrt μ))) ^ M := by
    rw [div_pow, div_pow]
    have h1 : (∫ φ : LatField (2 * h), u (φ p) * latCosineWeight κ m_γ μ β Real.pi φ) ^ M /
          (latCosineZ (2 * h) κ m_γ μ β Real.pi) ^ M ≤
        (∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) /
          latCosineZ (2 * h) κ m_γ μ β Real.pi := by
      have hdiv := div_le_div_of_nonneg_right hcb (pow_pos hZ M).le
      refine hdiv.trans_eq ?_
      have hM1 : M = 1 + (M - 1) := by omega
      have hpow : (latCosineZ (2 * h) κ m_γ μ β Real.pi) ^ M =
          latCosineZ (2 * h) κ m_γ μ β Real.pi * (latCosineZ (2 * h) κ m_γ μ β Real.pi) ^ (M - 1) := by
        conv_lhs => rw [hM1]
        rw [pow_add, pow_one]
      rw [hpow]; field_simp [hZ.ne']
    refine h1.trans ?_
    have h2 : (∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) /
          latCosineZ (2 * h) κ m_γ μ β Real.pi =
        (Real.exp (-((M : ℝ) * μ)) *
          ∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), u (φ y)) * latCosineWeight κ m_γ μ β Real.pi φ) /
        (Real.exp (-((M : ℝ) * μ)) * latCosineZ (2 * h) κ m_γ μ β Real.pi) := by
      field_simp [(Real.exp_pos _).ne', hZ.ne']
    rw [h2]
    exact div_le_div₀ (pow_nonneg (integral_nonneg fun _ => mul_nonneg (hu_nn _) (Real.exp_pos _).le) M)
      hall_le (pow_pos (div_pos (wellLowerConst_pos m_γ β) (by positivity)) M) hZ_low
  exact le_of_pow_le_pow_left₀ hM_pos.ne' (div_nonneg (integral_nonneg fun _ => mul_nonneg (hu_nn _) (Real.exp_pos _).le)
    (div_nonneg (wellLowerConst_pos m_γ β).le (by positivity))) hpow_le

/-- **Volume-, `κ`-, and `μ`-Independent Exponential Tilt Bound at `θ = π`:**
`∫ exp((m_γ² / 4) (φ p)²) ∂P ≤ laplaceConst (m_γ / √2) β / wellLowerConst m_γ β`. -/
theorem latCosine_exp_tilt_bound {h : ℕ} (hh : 1 ≤ h) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (2 * h)) :
    Integrable (fun φ : LatField (2 * h) => Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2))
      (latCosineMeasure (2 * h) κ m_γ μ β Real.pi) ∧
    ∫ φ : LatField (2 * h), Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)
      ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi ≤
      laplaceConst (m_γ / Real.sqrt 2) β / wellLowerConst m_γ β := by
  have hμ_pos : 0 < μ := by linarith
  let P := latCosineMeasure (2 * h) κ m_γ μ β Real.pi
  let C_exp : ℝ := laplaceConst (m_γ / Real.sqrt 2) β / wellLowerConst m_γ β
  have hC_pos : 0 < C_exp := div_pos (laplaceConst_pos (div_pos hm (Real.sqrt_pos.mpr zero_lt_two)) hβ) (wellLowerConst_pos m_γ β)
  let u : ℕ → ℝ → ℝ := fun n t => min (Real.exp ((m_γ ^ 2 / 4) * t ^ 2)) (n : ℝ)
  have hu_le : ∀ n : ℕ, ∫ φ : LatField (2 * h), u n (φ p) ∂P ≤ C_exp := fun n => by
    have hu_int : Integrable (fun t : ℝ => u n t * Real.exp (-shiftedCosPot m_γ μ β t)) volume :=
      ((integrable_exp_neg_shiftedCosPot hm hμ_pos.le β).const_mul (n : ℝ)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)) |>.min continuous_const).mul
          (by unfold shiftedCosPot; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg n)) (Real.exp_pos _).le)]
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans_eq (by ring))
    have hcb := latCosine_single_site_chessboard_le hh hκ hm hβ hμ1 hμκ p (u n)
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable.min measurable_const)
      (fun t => le_min (Real.exp_pos _).le (Nat.cast_nonneg n)) ⟨n, fun t => min_le_right _ _⟩ hu_int
    have hnum_le : ∫ t : ℝ, u n t * Real.exp (-shiftedCosPot m_γ μ β t) ≤
        laplaceConst (m_γ / Real.sqrt 2) β / (β * Real.sqrt μ) := by
      have htilt_int : Integrable (fun t : ℝ => Real.exp ((m_γ ^ 2 / 4) * t ^ 2 - shiftedCosPot m_γ μ β t)) volume := by
        have heq : (fun t : ℝ => Real.exp ((m_γ ^ 2 / 4) * t ^ 2 - shiftedCosPot m_γ μ β t)) =
            fun t => Real.exp (-shiftedCosPot (m_γ / Real.sqrt 2) μ β t) := funext fun t => by
          unfold shiftedCosPot; congr 1; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
        rw [heq]; exact integrable_exp_neg_shiftedCosPot (div_pos hm (Real.sqrt_pos.mpr zero_lt_two)) hμ_pos.le β
      refine (integral_mono hu_int htilt_int fun t => ?_).trans (integral_exp_tilt_neg_shiftedCosPot_le hm hβ hμ1)
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
    calc ∫ φ : LatField (2 * h), u n (φ p) ∂P
        ≤ (∫ t : ℝ, u n t * Real.exp (-shiftedCosPot m_γ μ β t)) / (wellLowerConst m_γ β / (β * Real.sqrt μ)) := hcb
      _ ≤ (laplaceConst (m_γ / Real.sqrt 2) β / (β * Real.sqrt μ)) / (wellLowerConst m_γ β / (β * Real.sqrt μ)) :=
          div_le_div_of_nonneg_right hnum_le (div_nonneg (wellLowerConst_pos m_γ β).le (by positivity))
      _ = C_exp := by
          dsimp only [C_exp]; field_simp [hβ.ne', (Real.sqrt_pos.mpr hμ_pos).ne', (wellLowerConst_pos m_γ β).ne']
  have hsup : ∀ φ : LatField (2 * h), ENNReal.ofReal (Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)) =
      ⨆ n : ℕ, ENNReal.ofReal (u n (φ p)) := fun φ => by
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2))
      refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
      simp [u, min_eq_left hN]
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hm_exp : Measurable (fun φ : LatField (2 * h) => Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply p).pow_const 2))
  have hlint_le : ∫⁻ φ : LatField (2 * h), ENNReal.ofReal (Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)) ∂P ≤
      ENNReal.ofReal C_exp := by
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun (n : ℕ) (φ : LatField (2 * h)) => ENNReal.ofReal (u n (φ p)))
      (fun n => (hm_exp.min measurable_const).ennreal_ofReal)
      (fun m n hmn φ => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
    refine iSup_le fun n => ?_
    have hun_int : Integrable (fun φ : LatField (2 * h) => u n (φ p)) P := by
      have _ := isProbabilityMeasure_latCosineMeasure (2 * h) hκ hm μ β Real.pi
      refine (integrable_const (n : ℝ)).mono' (hm_exp.min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun φ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hun_int (Eventually.of_forall fun φ => le_min (Real.exp_pos _).le (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hu_le n)
  have hint_exp : Integrable (fun φ : LatField (2 * h) => Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)) P := by
    refine ⟨hm_exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (le_of_eq ?_) (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_congr fun φ => by simp [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  refine ⟨hint_exp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC_pos.le,
    ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact hlint_le

/-- **Volume-, `κ`-, and `μ`-Independent Even Moment Bound at `θ = π`:**
for every `k : ℕ`, `∫ (φ p)^{2k} ∂P ≤ (4 / m_γ²)^k * k! * (laplaceConst (m_γ / √2) β / wellLowerConst m_γ β)`. -/
theorem latCosine_site_even_moment_le {h : ℕ} (hh : 1 ≤ h) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (2 * h)) (k : ℕ) :
    ∫ φ : LatField (2 * h), (φ p) ^ (2 * k) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi ≤
      (4 / m_γ ^ 2) ^ k * (k.factorial : ℝ) *
        (laplaceConst (m_γ / Real.sqrt 2) β / wellLowerConst m_γ β) := by
  obtain ⟨hexp_int, hexp_le⟩ := latCosine_exp_tilt_bound hh hκ hm hβ hμ1 hμκ p
  have hpow_int : Integrable (fun φ : LatField (2 * h) => (φ p) ^ (2 * k))
      (latCosineMeasure (2 * h) κ m_γ μ β Real.pi) := by
    have h1 := integrable_abs_pow_latCosineMeasure (N := 2 * h) hκ hm μ β Real.pi p (2 * k)
    refine h1.congr (Eventually.of_forall fun φ => ?_)
    dsimp only; rw [pow_mul, sq_abs, ← pow_mul]
  have hpt : ∀ φ : LatField (2 * h), (φ p) ^ (2 * k) ≤
      ((4 / m_γ ^ 2) ^ k * (k.factorial : ℝ)) * Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2) := fun φ => by
    have hx := Real.pow_div_factorial_le_exp ((m_γ ^ 2 / 4) * (φ p) ^ 2) (by positivity) k
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (4 / m_γ ^ 2) ^ k * (k.factorial : ℝ))
    refine le_trans (le_of_eq ?_) hmul
    rw [mul_pow, pow_mul]
    have h1 : (4 / m_γ ^ 2) ^ k * (m_γ ^ 2 / 4) ^ k = 1 := by
      rw [← mul_pow, show (4 / m_γ ^ 2) * (m_γ ^ 2 / 4) = 1 by field_simp [hm.ne'], one_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc ((φ p) ^ 2) ^ k = 1 * ((φ p) ^ 2) ^ k := (one_mul _).symm
      _ = (4 / m_γ ^ 2) ^ k * (m_γ ^ 2 / 4) ^ k * ((φ p) ^ 2) ^ k := by rw [h1]
      _ = (4 / m_γ ^ 2) ^ k * (k.factorial : ℝ) * ((m_γ ^ 2 / 4) ^ k * ((φ p) ^ 2) ^ k / (k.factorial : ℝ)) := by
          field_simp [hfac]
  calc ∫ φ : LatField (2 * h), (φ p) ^ (2 * k) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi
      ≤ ∫ φ : LatField (2 * h), ((4 / m_γ ^ 2) ^ k * (k.factorial : ℝ)) *
          Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi :=
        integral_mono hpow_int (hexp_int.const_mul _) hpt
    _ = ((4 / m_γ ^ 2) ^ k * (k.factorial : ℝ)) *
          ∫ φ : LatField (2 * h), Real.exp ((m_γ ^ 2 / 4) * (φ p) ^ 2)
            ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **Volume-Uniform Barrier Probability Bound at `θ = π`:**
`P.real {φ | |φ p| ≤ π / (2 β)} ≤ (π / wellLowerConst m_γ β) * √μ * exp(-μ)`. -/
theorem latCosine_barrier_prob_le {h : ℕ} (hh : 1 ≤ h) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (2 * h)) :
    (latCosineMeasure (2 * h) κ m_γ μ β Real.pi).real {φ : LatField (2 * h) | |φ p| ≤ Real.pi / (2 * β)} ≤
      (Real.pi / wellLowerConst m_γ β) * Real.sqrt μ * Real.exp (-μ) := by
  have hμ_pos : 0 < μ := by linarith
  let B : Set ℝ := Set.Icc (-(Real.pi / (2 * β))) (Real.pi / (2 * β))
  let u : ℝ → ℝ := B.indicator (fun _ => 1)
  have hu_int : Integrable (fun t : ℝ => u t * Real.exp (-shiftedCosPot m_γ μ β t)) volume := by
    have heq : (fun t : ℝ => u t * Real.exp (-shiftedCosPot m_γ μ β t)) =
        B.indicator (fun t => Real.exp (-shiftedCosPot m_γ μ β t)) := funext fun t => by
      by_cases ht : t ∈ B <;> simp [u, ht]
    rw [heq]; exact (integrable_exp_neg_shiftedCosPot hm hμ_pos.le β).indicator measurableSet_Icc
  have hcb := latCosine_single_site_chessboard_le hh hκ hm hβ hμ1 hμκ p u
    (measurable_const.indicator measurableSet_Icc)
    (fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    ⟨1, fun t => by by_cases ht : t ∈ B <;> simp [u, ht]⟩ hu_int
  have hprob_eq : (latCosineMeasure (2 * h) κ m_γ μ β Real.pi).real
        {φ : LatField (2 * h) | |φ p| ≤ Real.pi / (2 * β)} =
      ∫ φ : LatField (2 * h), u (φ p) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi := by
    have hset : {φ : LatField (2 * h) | |φ p| ≤ Real.pi / (2 * β)} = (fun φ : LatField (2 * h) => φ p) ⁻¹' B := by
      ext φ; simp [B, abs_le]
    have hmset : MeasurableSet {φ : LatField (2 * h) | |φ p| ≤ Real.pi / (2 * β)} := by
      rw [hset]; exact measurableSet_Icc.preimage (measurable_pi_apply p)
    have hind : (fun φ : LatField (2 * h) => u (φ p)) =
        {φ : LatField (2 * h) | |φ p| ≤ Real.pi / (2 * β)}.indicator (fun _ => (1 : ℝ)) := funext fun φ => by
      rw [hset]; by_cases hφ : φ p ∈ B <;> simp [u, hφ]
    rw [hind, integral_indicator_const _ hmset, smul_eq_mul, mul_one]
  rw [hprob_eq]
  have hnum : ∫ t : ℝ, u t * Real.exp (-shiftedCosPot m_γ μ β t) ≤ (Real.pi / β) * Real.exp (-μ) := by
    have heq : (fun t : ℝ => u t * Real.exp (-shiftedCosPot m_γ μ β t)) =
        B.indicator (fun t => Real.exp (-shiftedCosPot m_γ μ β t)) := funext fun t => by
      by_cases ht : t ∈ B <;> simp [u, ht]
    rw [heq, integral_indicator measurableSet_Icc]
    exact setIntegral_barrier_exp_neg_shiftedCosPot_le hm hβ hμ_pos.le
  calc ∫ φ : LatField (2 * h), u (φ p) ∂latCosineMeasure (2 * h) κ m_γ μ β Real.pi
      ≤ ((Real.pi / β) * Real.exp (-μ)) / (wellLowerConst m_γ β / (β * Real.sqrt μ)) :=
        hcb.trans (div_le_div_of_nonneg_right hnum (div_nonneg (wellLowerConst_pos m_γ β).le (by positivity)))
    _ = (Real.pi / wellLowerConst m_γ β) * Real.sqrt μ * Real.exp (-μ) := by
        field_simp [hβ.ne', (wellLowerConst_pos m_γ β).ne']

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
