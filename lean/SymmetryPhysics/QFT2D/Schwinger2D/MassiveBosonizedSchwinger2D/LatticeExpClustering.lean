/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeHeatBath

/-!
# Volume-Uniform Exponential Clustering on the 2D Periodic Lattice (`|μ| β² < m_γ²`)

Proves the uniform second-moment bound `latCosine_site_sq_le` and volume-uniform exponential decay
`latCosine_exp_clustering` on `Lat2D N = Fin N × Fin N` for every `N ≥ 2`, `κ ≥ 0`, `m_γ > 0`,
`|μ| β² < m_γ²`, and CP-symmetric angle `θ ∈ {0, π}` (explicitly including `β = 2√π`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 3. Variance Bound and Volume-Uniform Exponential Clustering -/

/-- Uniform second-moment bound `∫ (φ y)² ∂μ ≤ 1 / (m_γ² - |μ| β²)` for `N ≥ 2` and `θ ∈ {0, π}`. -/
theorem latCosine_site_sq_le {N : ℕ} (hN : 2 ≤ N) {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hθ : θ = 0 ∨ θ = Real.pi) (y : Lat2D N) :
    ∫ φ : LatField N, (φ y) ^ 2 ∂latCosineMeasure N κ m_γ μ β θ ≤ 1 / (m_γ ^ 2 - |μ| * β ^ 2) := by
  let P := latCosineMeasure N κ m_γ μ β θ
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β θ
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  set r : ℝ := 4 * κ / α
  have hα : 0 < α := by dsimp [α]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hα.le
  have hr_lt1 : r < 1 := (div_lt_one hα).mpr (by dsimp [α]; linarith)
  have hsq_int : ∀ w : Lat2D N, Integrable (fun φ : LatField N => (φ w) ^ 2) P := fun w => by
    simpa [sq_abs] using integrable_abs_pow_latCosineMeasure (N := N) hκ hm μ β θ w 2
  have hstat := integral_latHeatBathOp hN hκ hm μ β θ y (hsq_int y)
  have hhb_le : ∀ φ : LatField N,
      latHeatBathOp κ m_γ μ β θ y (fun ψ => (ψ y) ^ 2) φ ≤
        1 / α + (latNbrField κ y φ / α) ^ 2 := fun φ => by
    unfold latHeatBathOp
    simpa only [Function.update_self] using siteTilt_sq_le hκ hm hsub hθ (h := latNbrField κ y φ)
  have hnbr_sq : ∀ φ : LatField N,
      (latNbrField κ y φ / α) ^ 2 ≤
        (r ^ 2 / 4) * ((φ (finSuccMod y.1, y.2)) ^ 2 + (φ (finPredMod y.1, y.2)) ^ 2 +
          (φ (y.1, finSuccMod y.2)) ^ 2 + (φ (y.1, finPredMod y.2)) ^ 2) := fun φ => by
    unfold latNbrField
    have hcs : (φ (finSuccMod y.1, y.2) + φ (finPredMod y.1, y.2) +
        φ (y.1, finSuccMod y.2) + φ (y.1, finPredMod y.2)) ^ 2 ≤
        4 * ((φ (finSuccMod y.1, y.2)) ^ 2 + (φ (finPredMod y.1, y.2)) ^ 2 +
          (φ (y.1, finSuccMod y.2)) ^ 2 + (φ (y.1, finPredMod y.2)) ^ 2) := by
      nlinarith [sq_nonneg (φ (finSuccMod y.1, y.2) - φ (finPredMod y.1, y.2)),
        sq_nonneg (φ (finSuccMod y.1, y.2) - φ (y.1, finSuccMod y.2)),
        sq_nonneg (φ (finSuccMod y.1, y.2) - φ (y.1, finPredMod y.2)),
        sq_nonneg (φ (finPredMod y.1, y.2) - φ (y.1, finSuccMod y.2)),
        sq_nonneg (φ (finPredMod y.1, y.2) - φ (y.1, finPredMod y.2)),
        sq_nonneg (φ (y.1, finSuccMod y.2) - φ (y.1, finPredMod y.2))]
    have hrew : (κ * (φ (finSuccMod y.1, y.2) + φ (finPredMod y.1, y.2) +
        φ (y.1, finSuccMod y.2) + φ (y.1, finPredMod y.2)) / α) ^ 2 =
        (r ^ 2 / 16) * (φ (finSuccMod y.1, y.2) + φ (finPredMod y.1, y.2) +
          φ (y.1, finSuccMod y.2) + φ (y.1, finPredMod y.2)) ^ 2 := by
      dsimp only [r]; field_simp [hα.ne']; ring
    rw [hrew]; nlinarith [sq_nonneg r]
  have hdom_int : Integrable (fun φ : LatField N => 1 / α +
      (r ^ 2 / 4) * ((φ (finSuccMod y.1, y.2)) ^ 2 + (φ (finPredMod y.1, y.2)) ^ 2 +
        (φ (y.1, finSuccMod y.2)) ^ 2 + (φ (y.1, finPredMod y.2)) ^ 2)) P :=
    (integrable_const _).add ((((hsq_int _).add (hsq_int _)).add (hsq_int _)).add (hsq_int _) |>.const_mul _)
  have hhb_int : Integrable (latHeatBathOp κ m_γ μ β θ y (fun ψ => (ψ y) ^ 2)) P := by
    refine hdom_int.mono' ?_ (Eventually.of_forall fun φ => ?_)
    · have hmeas : Measurable (latHeatBathOp κ m_γ μ β θ y (fun ψ => (ψ y) ^ 2)) := by
        -- Continuous in `h = latNbrField` or measurable via `StronglyMeasurable.integral_prod_left`
        unfold latHeatBathOp siteTiltExpect
        simp only [Function.update_self]
        have hh_m : Measurable (latNbrField κ y) := by
          unfold latNbrField
          exact measurable_const.mul ((((measurable_pi_apply (finSuccMod y.1, y.2)).add
            (measurable_pi_apply (finPredMod y.1, y.2))).add
            (measurable_pi_apply (y.1, finSuccMod y.2))).add
            (measurable_pi_apply (y.1, finPredMod y.2)))
        have hw_m : Measurable (fun p : LatField N × ℝ => siteTiltWeight κ m_γ μ β θ (latNbrField κ y p.1) p.2) := by
          unfold siteTiltWeight siteQuadCosW cosineSitePot
          exact Real.continuous_exp.measurable.comp (((measurable_const.mul (measurable_snd.pow_const 2)).add
            ((measurable_const.mul (measurable_snd.pow_const 2)).sub
              (measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_snd).sub measurable_const))))).neg.add
            ((hh_m.comp measurable_fst).mul measurable_snd))
        have hZ_m : StronglyMeasurable (fun φ : LatField N => siteTiltZ κ m_γ μ β θ (latNbrField κ y φ)) :=
          StronglyMeasurable.integral_prod_right hw_m.stronglyMeasurable
        exact (StronglyMeasurable.integral_prod_right
          ((measurable_snd.pow_const 2).mul (hw_m.div (hZ_m.measurable.comp measurable_fst))).stronglyMeasurable).measurable
      exact hmeas.aestronglyMeasurable
    · have hnn : 0 ≤ latHeatBathOp κ m_γ μ β θ y (fun ψ => (ψ y) ^ 2) φ := by
        unfold latHeatBathOp siteTiltExpect
        exact integral_nonneg fun t => mul_nonneg (sq_nonneg _)
          (div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (hhb_le φ).trans (add_le_add le_rfl (hnbr_sq φ))
  have hmono := integral_mono hhb_int hdom_int fun φ => (hhb_le φ).trans (add_le_add le_rfl (hnbr_sq φ))
  rw [hstat] at hmono
  have hsum_int : ∫ φ : LatField N, (1 / α +
      (r ^ 2 / 4) * ((φ (finSuccMod y.1, y.2)) ^ 2 + (φ (finPredMod y.1, y.2)) ^ 2 +
        (φ (y.1, finSuccMod y.2)) ^ 2 + (φ (y.1, finPredMod y.2)) ^ 2)) ∂P =
      1 / α + r ^ 2 * ∫ φ : LatField N, (φ y) ^ 2 ∂P := by
    have h12 : Integrable (fun φ : LatField N => (φ (finSuccMod y.1, y.2)) ^ 2 +
        (φ (finPredMod y.1, y.2)) ^ 2) P :=
      (hsq_int (finSuccMod y.1, y.2)).add (hsq_int (finPredMod y.1, y.2))
    have h123 : Integrable (fun φ : LatField N => (φ (finSuccMod y.1, y.2)) ^ 2 +
        (φ (finPredMod y.1, y.2)) ^ 2 + (φ (y.1, finSuccMod y.2)) ^ 2) P :=
      h12.add (hsq_int (y.1, finSuccMod y.2))
    have h4int : Integrable (fun φ : LatField N => (φ (finSuccMod y.1, y.2)) ^ 2 +
        (φ (finPredMod y.1, y.2)) ^ 2 + (φ (y.1, finSuccMod y.2)) ^ 2 + (φ (y.1, finPredMod y.2)) ^ 2) P :=
      h123.add (hsq_int (y.1, finPredMod y.2))
    rw [integral_add (integrable_const _) (h4int.const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul,
      integral_add h123 (hsq_int (y.1, finPredMod y.2)),
      integral_add h12 (hsq_int (y.1, finSuccMod y.2)),
      integral_add (hsq_int (finSuccMod y.1, y.2)) (hsq_int (finPredMod y.1, y.2))]
    have hN0 : 0 < N := by omega
    dsimp only [P]
    rw [integral_site_sq_eq_of_shift hN0 κ m_γ μ β θ (finSuccMod y.1, y.2) y,
      integral_site_sq_eq_of_shift hN0 κ m_γ μ β θ (finPredMod y.1, y.2) y,
      integral_site_sq_eq_of_shift hN0 κ m_γ μ β θ (y.1, finSuccMod y.2) y,
      integral_site_sq_eq_of_shift hN0 κ m_γ μ β θ (y.1, finPredMod y.2) y]; ring
  rw [hsum_int] at hmono
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hvar_le : ∫ φ : LatField N, (φ y) ^ 2 ∂P ≤ 1 / (α * (1 - r ^ 2)) := by
    rw [le_div_iff₀ (mul_pos hα h1mr)]
    have hmul := mul_le_mul_of_nonneg_left (show (1 - r ^ 2) * ∫ φ : LatField N, (φ y) ^ 2 ∂P ≤ 1 / α by linarith) hα.le
    rw [mul_one_div_cancel hα.ne'] at hmul; linarith
  have hα_eq : m_γ ^ 2 - |μ| * β ^ 2 = α * (1 - r) := by
    have hα' : 4 * κ + m_γ ^ 2 - |μ| * β ^ 2 ≠ 0 := hα.ne'
    dsimp only [α, r]; field_simp [hα']; ring
  refine hvar_le.trans ?_
  rw [hα_eq]
  exact one_div_le_one_div_of_le (mul_pos hα (by linarith)) (mul_le_mul_of_nonneg_left (by nlinarith) hα.le)

/-- Coordinatewise Lipschitz predicate on `LatField N`. -/
def IsLatLip {N : ℕ} (L : Lat2D N → ℝ) (f : LatField N → ℝ) : Prop :=
  (∀ w, 0 ≤ L w) ∧ ∀ φ ψ : LatField N, |f φ - f ψ| ≤ ∑ w : Lat2D N, L w * |φ w - ψ w|

lemma isLatLip_latHeatBathOp {N : ℕ} (hN : 2 ≤ N) {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (z : Lat2D N) {L : Lat2D N → ℝ} {f : LatField N → ℝ}
    (hf : IsLatLip L f) :
    let α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
    let L' : Lat2D N → ℝ := fun w => if w = z then 0 else L w + (κ / α) * (latNbrMult z w : ℝ) * L z
    IsLatLip L' (latHeatBathOp κ m_γ μ β θ z f) := by
  intro α L'
  have hα : 0 < α := by dsimp [α]; linarith
  have hL_nn := hf.1; have hL_lip := hf.2
  refine ⟨fun w => by
    dsimp [L']; split_ifs
    · exact le_rfl
    · exact add_nonneg (hL_nn w) (mul_nonneg (mul_nonneg (div_nonneg hκ hα.le) (Nat.cast_nonneg _)) (hL_nn z)),
    fun φ ψ => ?_⟩
  have hdiff_f : ∀ t : ℝ, |f (Function.update φ z t) - f (Function.update ψ z t)| ≤
      ∑ w ∈ Finset.univ.erase z, L w * |φ w - ψ w| := fun t => by
    refine (hL_lip _ _).trans_eq ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), Function.update_self, Function.update_self,
      sub_self, abs_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun w hw => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hw).1, Function.update_of_ne (Finset.mem_erase.mp hw).1]
  have hpart1 : |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) (latNbrField κ z φ) -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z φ)| ≤
      ∑ w ∈ Finset.univ.erase z, L w * |φ w - ψ w| := by
    let hφ := latNbrField κ z φ
    let p := siteTiltDensity κ m_γ μ β θ hφ
    have hglip : ∀ u : LatField N, Integrable (fun t => f (Function.update u z t) * p t) volume := fun u => by
      have hp_int : Integrable p volume := (integrable_siteTiltWeight hκ hm μ β θ hφ).div_const _
      have ht_int : Integrable (fun t => |t| * p t) volume :=
        ((integrable_abs_pow_siteTiltWeight hκ hm μ β θ hφ 1).div_const _).congr
          (Eventually.of_forall fun t => by dsimp only; unfold p siteTiltDensity; rw [pow_one, mul_div_assoc])
      have hdom : Integrable (fun t => (L z * |t| + |f (Function.update u z 0)|) * p t) volume :=
        ((ht_int.const_mul (L z)).add (hp_int.const_mul |f (Function.update u z 0)|)).congr
          (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
      have hcont_f : Continuous (fun t => f (Function.update u z t)) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨L z, hL_nn z⟩) fun x y => by
          have h1 := hL_lip (Function.update u z x) (Function.update u z y)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at h1
          have h0 : ∑ w ∈ Finset.univ.erase z, L w * |Function.update u z x w - Function.update u z y w| = 0 :=
            Finset.sum_eq_zero fun w hw => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
                Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
          rw [h0, add_zero, Function.update_self, Function.update_self] at h1
          rw [Real.dist_eq, Real.dist_eq]; exact h1).continuous
      have hcont_p : Continuous p := by unfold p siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot; fun_prop
      refine hdom.mono' (hcont_f.mul hcont_p).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      have hZ := siteTiltZ_pos hκ hm μ β θ hφ
      have hp_nn : 0 ≤ p t := div_nonneg (Real.exp_pos _).le hZ.le
      have hub : |f (Function.update u z t)| ≤ L z * |t| + |f (Function.update u z 0)| := by
        have h1 := hL_lip (Function.update u z t) (Function.update u z 0)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at h1
        have h0 : ∑ w ∈ Finset.univ.erase z, L w * |Function.update u z t w - Function.update u z 0 w| = 0 :=
          Finset.sum_eq_zero fun w hw => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
              Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
        rw [h0, add_zero, Function.update_self, Function.update_self, sub_zero] at h1
        linarith [abs_sub_abs_le_abs_sub (f (Function.update u z t)) (f (Function.update u z 0))]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
      exact mul_le_mul_of_nonneg_right hub hp_nn
    unfold siteTiltExpect
    rw [← integral_sub (hglip φ) (hglip ψ)]
    have h1 : |∫ t, (f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)| ≤
        ∫ t, (∑ w ∈ Finset.univ.erase z, L w * |φ w - ψ w|) * p t := by
      calc |∫ t, (f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)|
          ≤ ∫ t, |f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun t => f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)
        _ ≤ ∫ t, (∑ w ∈ Finset.univ.erase z, L w * |φ w - ψ w|) * p t :=
              integral_mono ((hglip φ).sub (hglip ψ)).abs
                (((integrable_siteTiltWeight hκ hm μ β θ hφ).div_const _).const_mul _) fun t => by
                  have hp_nn : 0 ≤ p t := div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ hφ).le
                  rw [← sub_mul, abs_mul, abs_of_nonneg hp_nn]
                  exact mul_le_mul_of_nonneg_right (hdiff_f t) hp_nn
    rwa [integral_const_mul, integral_siteTiltDensity hκ hm μ β θ hφ, mul_one] at h1
  have hpart2 : |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z φ) -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z ψ)| ≤
      ∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * |φ w - ψ w| := by
    have hg_lip : ∀ x y : ℝ, |f (Function.update ψ z x) - f (Function.update ψ z y)| ≤ L z * |x - y| := fun x y => by
      have h1 := hL_lip (Function.update ψ z x) (Function.update ψ z y)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at h1
      have h0 : ∑ w ∈ Finset.univ.erase z, L w * |Function.update ψ z x w - Function.update ψ z y w| = 0 :=
        Finset.sum_eq_zero fun w hw => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
            Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
      rwa [h0, add_zero, Function.update_self, Function.update_self] at h1
    have hlip := siteTiltExpect_lipschitz (θ := θ) hκ hm hsub (hL_nn z) hg_lip (latNbrField κ z ψ) (latNbrField κ z φ)
    have hh_diff : |latNbrField κ z φ - latNbrField κ z ψ| ≤
        κ * ∑ w : Lat2D N, (latNbrMult z w : ℝ) * |φ w - ψ w| := by
      have hsum_m : ∑ w : Lat2D N, (latNbrMult z w : ℝ) * |φ w - ψ w| =
          |φ (finSuccMod z.1, z.2) - ψ (finSuccMod z.1, z.2)| +
          |φ (finPredMod z.1, z.2) - ψ (finPredMod z.1, z.2)| +
          |φ (z.1, finSuccMod z.2) - ψ (z.1, finSuccMod z.2)| +
          |φ (z.1, finPredMod z.2) - ψ (z.1, finPredMod z.2)| := by
        unfold latNbrMult; push_cast
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_m]; unfold latNbrField; rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      have hrew : (φ (finSuccMod z.1, z.2) + φ (finPredMod z.1, z.2) + φ (z.1, finSuccMod z.2) + φ (z.1, finPredMod z.2)) -
          (ψ (finSuccMod z.1, z.2) + ψ (finPredMod z.1, z.2) + ψ (z.1, finSuccMod z.2) + ψ (z.1, finPredMod z.2)) =
          ((φ (finSuccMod z.1, z.2) - ψ (finSuccMod z.1, z.2)) + (φ (finPredMod z.1, z.2) - ψ (finPredMod z.1, z.2))) +
          ((φ (z.1, finSuccMod z.2) - ψ (z.1, finSuccMod z.2)) + (φ (z.1, finPredMod z.2) - ψ (z.1, finPredMod z.2))) := by ring
      rw [hrew]
      linarith [abs_add_le ((φ (finSuccMod z.1, z.2) - ψ (finSuccMod z.1, z.2)) + (φ (finPredMod z.1, z.2) - ψ (finPredMod z.1, z.2)))
        ((φ (z.1, finSuccMod z.2) - ψ (z.1, finSuccMod z.2)) + (φ (z.1, finPredMod z.2) - ψ (z.1, finPredMod z.2))),
        abs_add_le (φ (finSuccMod z.1, z.2) - ψ (finSuccMod z.1, z.2)) (φ (finPredMod z.1, z.2) - ψ (finPredMod z.1, z.2)),
        abs_add_le (φ (z.1, finSuccMod z.2) - ψ (z.1, finSuccMod z.2)) (φ (z.1, finPredMod z.2) - ψ (z.1, finPredMod z.2))]
    calc |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z φ) -
            siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z ψ)|
        ≤ (L z / α) * |latNbrField κ z φ - latNbrField κ z ψ| := hlip
      _ ≤ (L z / α) * (κ * ∑ w : Lat2D N, (latNbrMult z w : ℝ) * |φ w - ψ w|) :=
          mul_le_mul_of_nonneg_left hh_diff (div_nonneg (hL_nn z) hα.le)
      _ = ∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * |φ w - ψ w| := by
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum_eq : (∑ w ∈ Finset.univ.erase z, L w * |φ w - ψ w|) +
      (∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * |φ w - ψ w|) =
      ∑ w : Lat2D N, L' w * |φ w - ψ w| := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => L' w * |φ w - ψ w|) (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun w => (κ / α) * (latNbrMult z w : ℝ) * L z * |φ w - ψ w|) (Finset.mem_univ z)]
    simp only [L', ↓reduceIte, zero_mul, zero_add, latNbrMult_self_zero hN z, Nat.cast_zero, mul_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.mem_erase.mp hw).1]; ring
  have htri := abs_sub_le
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) (latNbrField κ z φ))
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z φ))
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z ψ))
  change |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) (latNbrField κ z φ) -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) (latNbrField κ z ψ)| ≤ _
  linarith

/-- **Volume-Uniform Exponential Clustering (`|μ| β² < m_γ²`, `θ ∈ {0, π}`):**
for all `N ≥ 2`, `κ ≥ 0`, `m_γ > 0`, `|μ| β² < m_γ²`, `θ ∈ {0, π}`, and all sites `x, y ∈ Lat2D N`:
1. `∫ φ x ∂μ = 0` (unbroken CP symmetry),
2. `∫ (φ y)² ∂μ ≤ 1 / (m_γ² - |μ| β²)`,
3. `|∫ φ x * φ y ∂μ| ≤ (1 / (m_γ² - |μ| β²)) * (4 κ / (4 κ + m_γ² - |μ| β²))^{d_{T²_N}(x, y)}`. -/
theorem latCosine_exp_clustering {N : ℕ} (hN : 2 ≤ N) {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hθ : θ = 0 ∨ θ = Real.pi) (x y : Lat2D N) :
    let P := latCosineMeasure N κ m_γ μ β θ
    (∫ φ : LatField N, φ x ∂P = 0) ∧
    (∫ φ : LatField N, (φ y) ^ 2 ∂P ≤ 1 / (m_γ ^ 2 - |μ| * β ^ 2)) ∧
    |∫ φ : LatField N, φ x * φ y ∂P| ≤
      (1 / (m_γ ^ 2 - |μ| * β ^ 2)) *
        (4 * κ / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2)) ^ torusDistL1 x y := by
  intro P
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β θ
  have hmean0 : ∀ w : Lat2D N, ∫ φ : LatField N, φ w ∂P = 0 := fun w => by
    rcases hθ with rfl | rfl
    · have hmp : MeasurePreserving (fun φ : LatField N => -φ) P P :=
        ⟨measurable_pi_lambda _ fun u => (measurable_pi_apply u).neg, latCosineMeasure_cp_zero N κ m_γ μ β⟩
      have h1 := (hmp.integral_comp' (f := MeasurableEquiv.neg (LatField N)) (g := fun φ : LatField N => φ w)).symm
      simp only [MeasurableEquiv.neg_apply] at h1
      have h2 : ∫ φ : LatField N, (-φ) w ∂P = -(∫ φ : LatField N, φ w ∂P) := by simp only [Pi.neg_apply, integral_neg]
      linarith
    · exact integral_site_eq_zero_at_pi κ m_γ μ β w
  have hvar := latCosine_site_sq_le hN hκ hm hsub hθ y
  refine ⟨hmean0 x, hvar, ?_⟩
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  set r : ℝ := 4 * κ / α
  have hα : 0 < α := by dsimp [α]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hα.le
  have hr_lt1 : r < 1 := (div_lt_one hα).mpr (by dsimp [α]; linarith)
  have hsq_int : ∀ w : Lat2D N, Integrable (fun φ : LatField N => (φ w) ^ 2) P := fun w => by
    simpa [sq_abs] using integrable_abs_pow_latCosineMeasure (N := N) hκ hm μ β θ w 2
  have hprod_int : ∀ w : Lat2D N, Integrable (fun φ : LatField N => |φ w| * |φ y|) P := fun w => by
    refine (((hsq_int w).add (hsq_int y)).div_const 2).mono'
      (((continuous_abs.measurable.comp (measurable_pi_apply w)).mul
        (continuous_abs.measurable.comp (measurable_pi_apply y))).aestronglyMeasurable)
      (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|φ w| - |φ y|), sq_abs (φ w), sq_abs (φ y)]
  -- For any `IsLatLip L f`, `f(φ) * φ y` is integrable and `|∫ f(φ) * φ y| ≤ (∑ L w) * ∫ (φ y)²`
  have hl_int : ∀ {L : Lat2D N → ℝ} {f : LatField N → ℝ}, IsLatLip L f →
      Integrable (fun φ : LatField N => f φ * φ y) P := fun {L} {f} hf => by
    have hf_cont : Continuous f := by
      rw [Metric.continuous_iff]; intro φ ε hε
      let K : ℝ := ∑ w : Lat2D N, L w
      have hK_nn : 0 ≤ K := Finset.sum_nonneg fun w _ => hf.1 w
      refine ⟨ε / (K + 1), by positivity, fun ψ hψ => ?_⟩
      rw [Real.dist_eq]
      have h1 := hf.2 ψ φ
      have h2 : ∑ w : Lat2D N, L w * |ψ w - φ w| ≤ K * dist ψ φ := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (dist_le_pi_dist ψ φ w) (hf.1 w)
      calc |f ψ - f φ| ≤ K * dist ψ φ := h1.trans h2
        _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hψ.le hK_nn
        _ < (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 < ε / (K + 1) by positivity]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hdom : Integrable (fun φ : LatField N => (∑ w : Lat2D N, L w * (|φ w| * |φ y|)) + |f 0| * |φ y|) P :=
      (integrable_finsetSum Finset.univ fun w _ => (hprod_int w).const_mul (L w)).add
        ((integrable_abs_pow_latCosineMeasure hκ hm μ β θ y 1 |>.congr (Eventually.of_forall fun _ => by simp)).const_mul |f 0|)
    refine hdom.mono' (hf_cont.mul (continuous_apply y)).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |f φ| ≤ (∑ w : Lat2D N, L w * |φ w|) + |f 0| := by
      have := hf.2 φ 0; simp only [Pi.zero_apply, sub_zero] at this
      linarith [abs_sub_abs_le_abs_sub (f φ) (f 0)]
    have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ y))
    refine hmul.trans_eq ?_; rw [add_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun w _ => by ring
  -- Distance-weighted seminorm `Ψ(L) = ∑ w, L w * r^(torusDistL1 w y)` and off-`y` sum `S(L) = ∑_{w ≠ y} L w`
  have hstep : ∀ {L : Lat2D N → ℝ} {f : LatField N → ℝ}, IsLatLip L f →
      ∃ L' f', IsLatLip L' f' ∧
        (∫ φ : LatField N, f' φ * φ y ∂P = ∫ φ : LatField N, f φ * φ y ∂P) ∧
        (∑ w : Lat2D N, L' w * r ^ torusDistL1 w y ≤ ∑ w : Lat2D N, L w * r ^ torusDistL1 w y) ∧
        (∑ w ∈ Finset.univ.erase y, L' w ≤
          (1 - (1 - r) / (Fintype.card (Lat2D N) : ℝ)) * ∑ w ∈ Finset.univ.erase y, L w) := by
    intro L f hf
    have hne : (Finset.univ.erase y).Nonempty := by
      have hcard : 1 < Fintype.card (Lat2D N) := by
        simp only [Lat2D, Fintype.card_prod, Fintype.card_fin]; nlinarith
      have h1 : 0 < (Finset.univ.erase y).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
      exact Finset.card_pos.mp h1
    obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (Finset.univ.erase y) L hne
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
    let L' : Lat2D N → ℝ := fun w => if w = z then 0 else L w + (κ / α) * (latNbrMult z w : ℝ) * L z
    let f' : LatField N → ℝ := latHeatBathOp κ m_γ μ β θ z f
    have hf' : IsLatLip L' f' := isLatLip_latHeatBathOp hN hκ hm hsub z hf
    refine ⟨L', f', hf', ?_, ?_, ?_⟩
    · have hhb_mul : (fun φ : LatField N => f' φ * φ y) =
          latHeatBathOp κ m_γ μ β θ z (fun φ => f φ * φ y) := funext fun φ => by
        unfold f' latHeatBathOp siteTiltExpect
        have hrew : (fun t : ℝ => f (Function.update φ z t) * Function.update φ z t y *
              siteTiltDensity κ m_γ μ β θ (latNbrField κ z φ) t) =
            fun t => (f (Function.update φ z t) * siteTiltDensity κ m_γ μ β θ (latNbrField κ z φ) t) * φ y :=
          funext fun t => by rw [Function.update_of_ne hzy.symm]; ring
        rw [hrew, integral_mul_const]
      rw [hhb_mul]
      exact integral_latHeatBathOp hN hκ hm μ β θ z (hl_int hf)
    · -- `Ψ(L') ≤ Ψ(L)`
      have hnbr_dist : ∀ w : Lat2D N, latNbrMult z w ≠ 0 → torusDistL1 z y ≤ torusDistL1 w y + 1 := fun w hw => by
        unfold latNbrMult at hw
        by_cases h1 : w = (finSuccMod z.1, z.2)
        · subst h1; unfold torusDistL1; linarith [torusDist1D_succ_le z.1 y.1]
        by_cases h2 : w = (finPredMod z.1, z.2)
        · subst h2; unfold torusDistL1; linarith [torusDist1D_pred_le z.1 y.1]
        by_cases h3 : w = (z.1, finSuccMod z.2)
        · subst h3; unfold torusDistL1; linarith [torusDist1D_succ_le z.2 y.2]
        by_cases h4 : w = (z.1, finPredMod z.2)
        · subst h4; unfold torusDistL1; linarith [torusDist1D_pred_le z.2 y.2]
        simp [h1, h2, h3, h4] at hw
      have hsplit : ∑ w : Lat2D N, L' w * r ^ torusDistL1 w y =
          (∑ w : Lat2D N, L w * r ^ torusDistL1 w y) - L z * r ^ torusDistL1 z y +
          ∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y := by
        rw [← Finset.add_sum_erase Finset.univ (fun w => L' w * r ^ torusDistL1 w y) (Finset.mem_univ z),
          ← Finset.add_sum_erase Finset.univ (fun w => L w * r ^ torusDistL1 w y) (Finset.mem_univ z),
          ← Finset.add_sum_erase Finset.univ (fun w => (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y) (Finset.mem_univ z)]
        simp only [L', ↓reduceIte, zero_mul, zero_add, latNbrMult_self_zero hN z, Nat.cast_zero, mul_zero]
        have hsum_er : ∑ w ∈ Finset.univ.erase z, (if w = z then 0 else L w + κ / α * ↑(latNbrMult z w) * L z) * r ^ torusDistL1 w y =
            (∑ w ∈ Finset.univ.erase z, L w * r ^ torusDistL1 w y) +
            ∑ w ∈ Finset.univ.erase z, κ / α * ↑(latNbrMult z w) * L z * r ^ torusDistL1 w y := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.mem_erase.mp hw).1]; ring
        rw [hsum_er]; ring
      rw [hsplit]
      suffices hle : ∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y ≤
          L z * r ^ torusDistL1 z y by linarith
      have hr_term : ∀ w : Lat2D N,
          (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y ≤
            (latNbrMult z w : ℝ) / 4 * (L z * r ^ torusDistL1 z y) := fun w => by
        by_cases hmw : latNbrMult z w = 0
        · simp [hmw]
        · have hd := hnbr_dist w hmw
          have hpow : r ^ (torusDistL1 w y + 1) ≤ r ^ torusDistL1 z y :=
            pow_le_pow_of_le_one hr_nn hr_lt1.le hd
          have hrew : (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y =
              (latNbrMult z w : ℝ) / 4 * (L z * r ^ (torusDistL1 w y + 1)) := by
            rw [pow_succ]; dsimp only [r]; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hf.1 z)) (by positivity)
      calc ∑ w : Lat2D N, (κ / α) * (latNbrMult z w : ℝ) * L z * r ^ torusDistL1 w y
          ≤ ∑ w : Lat2D N, (latNbrMult z w : ℝ) / 4 * (L z * r ^ torusDistL1 z y) := Finset.sum_le_sum fun w _ => hr_term w
        _ = (∑ w : Lat2D N, (latNbrMult z w : ℝ)) / 4 * (L z * r ^ torusDistL1 z y) := by
            rw [← Finset.sum_mul, Finset.sum_div]
        _ = L z * r ^ torusDistL1 z y := by rw [sum_latNbrMult]; ring
    · -- Off-`y` contraction: `S(L') ≤ (1 - (1 - r) / N²) * S(L)`
      have hcard_pos : (0 : ℝ) < (Fintype.card (Lat2D N) : ℝ) := by
        simp only [Lat2D, Fintype.card_prod, Fintype.card_fin]; positivity
      have hmax_ge : (∑ w ∈ Finset.univ.erase y, L w) / (Fintype.card (Lat2D N) : ℝ) ≤ L z := by
        rw [div_le_iff₀ hcard_pos]
        calc ∑ w ∈ Finset.univ.erase y, L w
            ≤ ∑ _w ∈ Finset.univ.erase y, L z := Finset.sum_le_sum fun w hw => hz_max w hw
          _ = ((Finset.univ.erase y).card : ℝ) * L z := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (Lat2D N) : ℝ) * L z := by
              refine mul_le_mul_of_nonneg_right ?_ (hf.1 z)
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase y))
          _ = L z * (Fintype.card (Lat2D N) : ℝ) := mul_comm _ _
      have hS_split : ∑ w ∈ Finset.univ.erase y, L' w ≤ (∑ w ∈ Finset.univ.erase y, L w) - (1 - r) * L z := by
        rw [← Finset.add_sum_erase (Finset.univ.erase y) L' hz_mem,
          ← Finset.add_sum_erase (Finset.univ.erase y) L hz_mem]
        simp only [L', ↓reduceIte, zero_add]
        have hsum_er : ∑ w ∈ (Finset.univ.erase y).erase z, (if w = z then 0 else L w + κ / α * ↑(latNbrMult z w) * L z) =
            (∑ w ∈ (Finset.univ.erase y).erase z, L w) +
            (κ / α) * L z * ∑ w ∈ (Finset.univ.erase y).erase z, (latNbrMult z w : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.mem_erase.mp hw).1]; ring
        rw [hsum_er]
        have hnbr_le : ∑ w ∈ (Finset.univ.erase y).erase z, (latNbrMult z w : ℝ) ≤ 4 := by
          calc ∑ w ∈ (Finset.univ.erase y).erase z, (latNbrMult z w : ℝ)
              ≤ ∑ w : Lat2D N, (latNbrMult z w : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun w => Nat.cast_nonneg _
            _ = 4 := sum_latNbrMult z
        have hmul := mul_le_mul_of_nonneg_left hnbr_le (mul_nonneg (div_nonneg hκ hα.le) (hf.1 z))
        have hr4 : (κ / α) * L z * 4 = r * L z := by dsimp only [r]; ring
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmax_ge (show 0 ≤ 1 - r by linarith)
      linarith [show (1 - (1 - r) / (Fintype.card (Lat2D N) : ℝ)) * ∑ w ∈ Finset.univ.erase y, L w =
        (∑ w ∈ Finset.univ.erase y, L w) - (1 - r) * ((∑ w ∈ Finset.univ.erase y, L w) / (Fintype.card (Lat2D N) : ℝ)) by ring]
  -- Iterate `k` times starting from `f₀(φ) = φ x`, `L₀(w) = 1_{w = x}`
  let q : ℝ := 1 - (1 - r) / (Fintype.card (Lat2D N) : ℝ)
  have hcard_ge4 : (4 : ℝ) ≤ (Fintype.card (Lat2D N) : ℝ) := by
    simp only [Lat2D, Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have : (1 - r) / (Fintype.card (Lat2D N) : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hq_lt1 : q < 1 := by
    dsimp only [q]; have : 0 < (1 - r) / (Fintype.card (Lat2D N) : ℝ) := div_pos (by linarith) (by linarith); linarith
  let L₀ : Lat2D N → ℝ := fun w => if w = x then 1 else 0
  have hf₀ : IsLatLip L₀ (fun φ : LatField N => φ x) :=
    ⟨fun w => by dsimp [L₀]; split_ifs <;> norm_num, fun φ ψ => by simp [L₀]⟩
  have hΨ₀ : ∑ w : Lat2D N, L₀ w * r ^ torusDistL1 w y = r ^ torusDistL1 x y := by
    simp [L₀]
  have hS₀ : ∑ w ∈ Finset.univ.erase y, L₀ w ≤ 1 := by
    calc ∑ w ∈ Finset.univ.erase y, L₀ w ≤ ∑ w : Lat2D N, L₀ w :=
          Finset.sum_le_univ_sum_of_nonneg fun w => hf₀.1 w
      _ = 1 := by simp [L₀]
  have hiter : ∀ k : ℕ, ∃ L f, IsLatLip L f ∧
      (∫ φ : LatField N, f φ * φ y ∂P = ∫ φ : LatField N, φ x * φ y ∂P) ∧
      (∑ w : Lat2D N, L w * r ^ torusDistL1 w y ≤ r ^ torusDistL1 x y) ∧
      (∑ w ∈ Finset.univ.erase y, L w ≤ q ^ k) := by
    intro k; induction k with
    | zero => exact ⟨L₀, fun φ => φ x, hf₀, rfl, hΨ₀.le, by simpa using hS₀⟩
    | succ k ih =>
      obtain ⟨L, f, hf, hint, hΨ, hS⟩ := ih
      obtain ⟨L', f', hf', hint', hΨ', hS'⟩ := hstep hf
      refine ⟨L', f', hf', hint'.trans hint, hΨ'.trans hΨ, ?_⟩
      calc ∑ w ∈ Finset.univ.erase y, L' w
          ≤ q * ∑ w ∈ Finset.univ.erase y, L w := hS'
        _ ≤ q * q ^ k := mul_le_mul_of_nonneg_left hS hq_nn
        _ = q ^ (k + 1) := (pow_succ' q k).symm
  -- For any `k`, `|∫ φ x * φ y| ≤ (r^{d(x,y)} + q^k) * ∫ (φ y)²`
  have hle_k : ∀ k : ℕ, |∫ φ : LatField N, φ x * φ y ∂P| ≤
      (r ^ torusDistL1 x y + q ^ k) * ∫ φ : LatField N, (φ y) ^ 2 ∂P := fun k => by
    obtain ⟨L, f, hf, hint, hΨ, hS⟩ := hiter k
    rw [← hint]
    have hLy : L y ≤ r ^ torusDistL1 x y := by
      have h1 : L y * r ^ torusDistL1 y y ≤ ∑ w : Lat2D N, L w * r ^ torusDistL1 w y :=
        Finset.single_le_sum (f := fun w : Lat2D N => L w * r ^ torusDistL1 w y)
          (fun w _ => mul_nonneg (hf.1 w) (pow_nonneg hr_nn _)) (Finset.mem_univ y)
      simpa [torusDistL1_self] using h1.trans hΨ
    have hsum_L : ∑ w : Lat2D N, L w ≤ r ^ torusDistL1 x y + q ^ k := by
      rw [← Finset.add_sum_erase Finset.univ L (Finset.mem_univ y)]; linarith
    have hf0_zero : ∫ φ : LatField N, f 0 * φ y ∂P = 0 := by
      rw [integral_const_mul, hmean0 y, mul_zero]
    have hfy_int : Integrable (fun φ : LatField N => f 0 * φ y) P := by
      have h1 := integrable_abs_pow_latCosineMeasure (N := N) hκ hm μ β θ y 1
      refine (h1.const_mul |f 0|).mono' (measurable_const.mul (measurable_pi_apply y)).aestronglyMeasurable
        (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs, abs_mul, pow_one]
    have hsub_eq : ∫ φ : LatField N, f φ * φ y ∂P = ∫ φ : LatField N, (f φ - f 0) * φ y ∂P := by
      have heq : (fun φ : LatField N => (f φ - f 0) * φ y) = fun φ => f φ * φ y - f 0 * φ y :=
        funext fun _ => by ring
      rw [heq, integral_sub (hl_int hf) hfy_int, hf0_zero, sub_zero]
    rw [hsub_eq]
    have hdom_int : Integrable (fun φ : LatField N => ∑ w : Lat2D N, L w * (|φ w| * |φ y|)) P :=
      integrable_finsetSum Finset.univ fun w _ => (hprod_int w).const_mul (L w)
    have hsub_int : Integrable (fun φ : LatField N => (f φ - f 0) * φ y) P := by
      have heq : (fun φ : LatField N => (f φ - f 0) * φ y) = fun φ => f φ * φ y - f 0 * φ y :=
        funext fun _ => by ring
      rw [heq]; exact (hl_int hf).sub hfy_int
    have hcs_w : ∀ w : Lat2D N, ∫ φ : LatField N, |φ w| * |φ y| ∂P ≤ ∫ φ : LatField N, (φ y) ^ 2 ∂P := fun w => by
      have hle : ∫ φ : LatField N, |φ w| * |φ y| ∂P ≤ ∫ φ : LatField N, ((φ w) ^ 2 + (φ y) ^ 2) / 2 ∂P :=
        integral_mono (hprod_int w) (((hsq_int w).add (hsq_int y)).div_const 2) fun φ => by
          nlinarith [sq_nonneg (|φ w| - |φ y|), sq_abs (φ w), sq_abs (φ y)]
      rw [integral_div, integral_add (hsq_int w) (hsq_int y),
        integral_site_sq_eq_of_shift (by omega : 0 < N) κ m_γ μ β θ w y] at hle
      linarith
    calc |∫ φ : LatField N, (f φ - f 0) * φ y ∂P|
        ≤ ∫ φ : LatField N, |(f φ - f 0) * φ y| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun φ : LatField N => (f φ - f 0) * φ y)
      _ ≤ ∫ φ : LatField N, (∑ w : Lat2D N, L w * (|φ w| * |φ y|)) ∂P :=
            integral_mono hsub_int.abs hdom_int fun φ => by
              rw [abs_mul]
              have h1 := hf.2 φ 0; simp only [Pi.zero_apply, sub_zero] at h1
              refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Lat2D N, L w * ∫ φ : LatField N, |φ w| * |φ y| ∂P := by
            rw [integral_finsetSum Finset.univ fun w _ => (hprod_int w).const_mul (L w)]
            exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
      _ ≤ ∑ w : Lat2D N, L w * ∫ φ : LatField N, (φ y) ^ 2 ∂P :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcs_w w) (hf.1 w)
      _ = (∑ w : Lat2D N, L w) * ∫ φ : LatField N, (φ y) ^ 2 ∂P := (Finset.sum_mul _ _ _).symm
      _ ≤ (r ^ torusDistL1 x y + q ^ k) * ∫ φ : LatField N, (φ y) ^ 2 ∂P :=
            mul_le_mul_of_nonneg_right hsum_L (integral_nonneg fun _ => sq_nonneg _)
  have hlim : Tendsto (fun k : ℕ => (r ^ torusDistL1 x y + q ^ k) * ∫ φ : LatField N, (φ y) ^ 2 ∂P)
      atTop (nhds (r ^ torusDistL1 x y * ∫ φ : LatField N, (φ y) ^ 2 ∂P)) := by
    simpa [add_zero] using ((tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1)).mul_const _)
  have hfinal := ge_of_tendsto hlim (Eventually.of_forall hle_k)
  calc |∫ φ : LatField N, φ x * φ y ∂P|
      ≤ r ^ torusDistL1 x y * ∫ φ : LatField N, (φ y) ^ 2 ∂P := hfinal
    _ ≤ r ^ torusDistL1 x y * (1 / (m_γ ^ 2 - |μ| * β ^ 2)) :=
        mul_le_mul_of_nonneg_left hvar (pow_nonneg hr_nn _)
    _ = (1 / (m_γ ^ 2 - |μ| * β ^ 2)) * r ^ torusDistL1 x y := mul_comm _ _

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
