/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeBoxBCMeasure

/-!
# Box-Independent Uniform Second-Moment Bound for Finite-Box Gibbs Measures

Proves the box-, site-, and boundary-condition-uniform second-moment bound
`latBoxBCMeasureExt_site_sq_le` in the uniformly convex regime `|μ| β² < m_γ²` for EVERY
`κ ≥ 0`, `m_γ > 0`, `β, θ ∈ ℝ`, and any uniformly bounded boundary condition `|η z| ≤ B`, using
the exact interior single-site DLR equation (`integral_z2HeatBathOp_latBoxBCMeasureExt`) and the
1D tilted variance bound (`siteTilt_sq_le_general`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Explicit box-independent uniform second-moment bound constant for `|μ| β² < m_γ²` and `|η| ≤ B`. -/
def boxSqBound (κ m_γ μ β θ B : ℝ) : ℝ :=
  let α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  let r : ℝ := 4 * κ / α
  let c₀ : ℝ := |siteTiltExpect κ m_γ μ β θ id 0|
  max (B ^ 2) (2 * (1 / α + (1 + 2 / (1 - r ^ 2)) * c₀ ^ 2) / (1 - r ^ 2))

lemma boxSqBound_nonneg {κ m_γ μ β θ B : ℝ} : 0 ≤ boxSqBound κ m_γ μ β θ B :=
  (sq_nonneg B).trans (le_max_left _ _)

/-- **Box-Independent Uniform Second-Moment Bound (`latBoxBCMeasureExt_site_sq_le`):**
for `|μ| β² < m_γ²`, arbitrary `κ ≥ 0, m_γ > 0, β, θ ∈ ℝ`, and any boundary condition with
`∀ z, |η z| ≤ B` (`0 ≤ B`), every finite box `V ⊆ ℤ²` and every site `z ∈ ℤ²` satisfy
`∫ (φ z)² ∂latBoxBCMeasureExt V κ m_γ μ β θ η ≤ boxSqBound κ m_γ μ β θ B`. -/
theorem latBoxBCMeasureExt_site_sq_le {κ m_γ μ β θ B : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (_hB : 0 ≤ B) {η : ℤ × ℤ → ℝ} (hη : ∀ z, |η z| ≤ B)
    (V : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    ∫ φ : ℤ × ℤ → ℝ, (φ z) ^ 2 ∂latBoxBCMeasureExt V κ m_γ μ β θ η ≤
      boxSqBound κ m_γ μ β θ B := by
  let P := latBoxBCMeasureExt V κ m_γ μ β θ η
  have _ := isProbabilityMeasure_latBoxBCMeasureExt V hκ hm μ β θ η
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  set r : ℝ := 4 * κ / α
  set c₀ : ℝ := |siteTiltExpect κ m_γ μ β θ id 0|
  have hα : 0 < α := by dsimp [α]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hα.le
  have hr_lt1 : r < 1 := (div_lt_one hα).mpr (by dsimp [α]; linarith)
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set t_y : ℝ := (1 - r ^ 2) / 2
  have ht_pos : 0 < t_y := by positivity
  have hsq_int : ∀ w : ℤ × ℤ, Integrable (fun φ : ℤ × ℤ → ℝ => (φ w) ^ 2) P := fun w =>
    (integrable_abs_pow_latBoxBCMeasureExt V hκ hm μ β θ η w 2).congr
      (Eventually.of_forall fun φ => sq_abs (φ w))
  have hout : ∀ w : ℤ × ℤ, w ∉ V → ∫ φ : ℤ × ℤ → ℝ, (φ w) ^ 2 ∂P ≤ B ^ 2 := fun w hw => by
    have heq : ∫ φ : ℤ × ℤ → ℝ, (φ w) ^ 2 ∂P = (η w) ^ 2 := by
      unfold P latBoxBCMeasureExt
      rw [integral_map (f := fun φ : ℤ × ℤ → ℝ => (φ w) ^ 2)
        (measurable_extendBoxField V η).aemeasurable ((continuous_apply w).pow 2).aestronglyMeasurable]
      have _ := isProbabilityMeasure_latBoxBCMeasure V hκ hm μ β θ η
      simp [extendBoxField, dif_neg hw]
    rw [heq]; have := hη w; nlinarith [abs_le.mp this]
  let S : Finset ℝ := insert (B ^ 2) (V.image fun w => ∫ φ : ℤ × ℤ → ℝ, (φ w) ^ 2 ∂P)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  let M : ℝ := S.max' hSne
  have hB2_le_M : B ^ 2 ≤ M := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hall_le_M : ∀ w : ℤ × ℤ, ∫ φ : ℤ × ℤ → ℝ, (φ w) ^ 2 ∂P ≤ M := fun w => by
    by_cases hw : w ∈ V
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
    · exact (hout w hw).trans hB2_le_M
  set C_const : ℝ := 1 / α + (1 + 2 / (1 - r ^ 2)) * c₀ ^ 2
  have hstep : ∀ w ∈ V, ∫ φ : ℤ × ℤ → ℝ, (φ w) ^ 2 ∂P ≤ C_const + ((1 + r ^ 2) / 2) * M := fun w hw => by
    rw [← integral_z2HeatBathOp_latBoxBCMeasureExt hκ hm μ β θ η hw (hsq_int w)]
    have hpt : ∀ φ : ℤ × ℤ → ℝ, z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2) φ ≤
        C_const + ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
          ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
           (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2)) := fun φ => by
      let h := κ * (φ (w.1 + 1, w.2) + φ (w.1 - 1, w.2) + φ (w.1, w.2 + 1) + φ (w.1, w.2 - 1))
      have h1 : z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2) φ ≤
          1 / α + (c₀ + |h| / α) ^ 2 := by
        unfold z2HeatBathOp; simp only [Function.update_self]
        exact siteTilt_sq_le_general hκ hm hsub
      have hyoung : (c₀ + |h| / α) ^ 2 ≤ (1 + 1 / t_y) * c₀ ^ 2 + (1 + t_y) * (h / α) ^ 2 := by
        have hsq : 0 ≤ (c₀ - t_y * (|h| / α)) ^ 2 := sq_nonneg _
        have hmul : t_y * (c₀ + |h| / α) ^ 2 ≤ (t_y + 1) * c₀ ^ 2 + t_y * (1 + t_y) * (|h| / α) ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul ht_pos.le
        have hrew : (|h| / α) ^ 2 = (h / α) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        rw [hrew] at hdiv
        refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
        · field_simp [ht_pos.ne']
        · field_simp [ht_pos.ne']
      have hinv_t : 1 / t_y = 2 / (1 - r ^ 2) := by dsimp [t_y]; field_simp [h1mr2.ne']
      have hcontr : (1 + t_y) * r ^ 2 ≤ (1 + r ^ 2) / 2 := by dsimp [t_y]; nlinarith [sq_nonneg r]
      have hcs : (h / α) ^ 2 ≤ r ^ 2 * ((1 / 4 : ℝ) *
          ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
           (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2)) := by
        have h4 : (φ (w.1 + 1, w.2) + φ (w.1 - 1, w.2) + φ (w.1, w.2 + 1) + φ (w.1, w.2 - 1)) ^ 2 ≤
            4 * ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
                 (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2) := by
          nlinarith [sq_nonneg (φ (w.1 + 1, w.2) - φ (w.1 - 1, w.2)),
            sq_nonneg (φ (w.1 + 1, w.2) - φ (w.1, w.2 + 1)),
            sq_nonneg (φ (w.1 + 1, w.2) - φ (w.1, w.2 - 1)),
            sq_nonneg (φ (w.1 - 1, w.2) - φ (w.1, w.2 + 1)),
            sq_nonneg (φ (w.1 - 1, w.2) - φ (w.1, w.2 - 1)),
            sq_nonneg (φ (w.1, w.2 + 1) - φ (w.1, w.2 - 1))]
        have heq : (h / α) ^ 2 = (r ^ 2 / 16) * (φ (w.1 + 1, w.2) + φ (w.1 - 1, w.2) + φ (w.1, w.2 + 1) + φ (w.1, w.2 - 1)) ^ 2 := by
          dsimp only [h, r]; field_simp [hα.ne']; ring
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ r ^ 2 / 16)
        linarith
      have hsum_nn : 0 ≤ (1 / 4 : ℝ) * ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
          (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2) := by positivity
      have h2 : (1 + t_y) * (h / α) ^ 2 ≤ ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
          ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
           (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2)) :=
        (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcontr hsum_nn)
      dsimp only [C_const]; rw [hinv_t] at hyoung; linarith
    have h4_int : Integrable (fun φ : ℤ × ℤ → ℝ =>
        (φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
        (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2) P :=
      (((hsq_int (w.1 + 1, w.2)).add (hsq_int (w.1 - 1, w.2))).add
        (hsq_int (w.1, w.2 + 1))).add (hsq_int (w.1, w.2 - 1))
    have hrhs_int : Integrable (fun φ : ℤ × ℤ → ℝ => C_const + ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
        ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
         (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2))) P :=
      (integrable_const C_const).add ((h4_int.const_mul (1 / 4 : ℝ)).const_mul ((1 + r ^ 2) / 2))
    have hlhs_int : Integrable (z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2)) P := by
      have hnn : ∀ φ, 0 ≤ z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2) φ := fun φ => by
        unfold z2HeatBathOp siteTiltExpect; simp only [Function.update_self]
        exact integral_nonneg fun t => mul_nonneg (sq_nonneg t) (div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ _).le)
      have hm_hb : Measurable (z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2)) := by
        unfold z2HeatBathOp siteTiltExpect; simp only [Function.update_self]
        have hh_m : Measurable (fun φ : ℤ × ℤ → ℝ =>
            κ * (φ (w.1 + 1, w.2) + φ (w.1 - 1, w.2) + φ (w.1, w.2 + 1) + φ (w.1, w.2 - 1))) :=
          measurable_const.mul ((((measurable_pi_apply (w.1 + 1, w.2)).add (measurable_pi_apply (w.1 - 1, w.2))).add
            (measurable_pi_apply (w.1, w.2 + 1))).add (measurable_pi_apply (w.1, w.2 - 1)))
        have hw_m : Measurable (fun q : ℝ × (ℤ × ℤ → ℝ) =>
            siteTiltWeight κ m_γ μ β θ (κ * (q.2 (w.1 + 1, w.2) + q.2 (w.1 - 1, w.2) + q.2 (w.1, w.2 + 1) + q.2 (w.1, w.2 - 1))) q.1) := by
          unfold siteTiltWeight siteQuadCosW cosineSitePot
          exact Real.continuous_exp.measurable.comp
            ((((measurable_const.mul (measurable_fst.pow_const 2)).add
              ((measurable_const.mul (measurable_fst.pow_const 2)).sub
                (measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_fst).sub measurable_const))))).neg).add
              ((hh_m.comp measurable_snd).mul measurable_fst))
        have hZ_m : StronglyMeasurable (fun φ : ℤ × ℤ → ℝ =>
            siteTiltZ κ m_γ μ β θ (κ * (φ (w.1 + 1, w.2) + φ (w.1 - 1, w.2) + φ (w.1, w.2 + 1) + φ (w.1, w.2 - 1)))) :=
          StronglyMeasurable.integral_prod_left hw_m.stronglyMeasurable
        have hker_m : StronglyMeasurable (fun q : ℝ × (ℤ × ℤ → ℝ) =>
            q.1 ^ 2 * (siteTiltWeight κ m_γ μ β θ
              (κ * (q.2 (w.1 + 1, w.2) + q.2 (w.1 - 1, w.2) + q.2 (w.1, w.2 + 1) + q.2 (w.1, w.2 - 1))) q.1 /
              siteTiltZ κ m_γ μ β θ (κ * (q.2 (w.1 + 1, w.2) + q.2 (w.1 - 1, w.2) + q.2 (w.1, w.2 + 1) + q.2 (w.1, w.2 - 1))))) :=
          ((measurable_fst.pow_const 2).mul (hw_m.div (hZ_m.measurable.comp measurable_snd))).stronglyMeasurable
        exact (StronglyMeasurable.integral_prod_left hker_m).measurable
      exact hrhs_int.mono' hm_hb.aestronglyMeasurable (Eventually.of_forall fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn φ)]; exact hpt φ)
    have hrhs_eval : ∫ φ : ℤ × ℤ → ℝ, (C_const + ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
        ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
         (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2))) ∂P =
        C_const + ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
          ((∫ φ, (φ (w.1 + 1, w.2)) ^ 2 ∂P) + (∫ φ, (φ (w.1 - 1, w.2)) ^ 2 ∂P) +
           (∫ φ, (φ (w.1, w.2 + 1)) ^ 2 ∂P) + (∫ φ, (φ (w.1, w.2 - 1)) ^ 2 ∂P))) := by
      have h12 : Integrable (fun φ : ℤ × ℤ → ℝ => (φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2) P :=
        (hsq_int (w.1 + 1, w.2)).add (hsq_int (w.1 - 1, w.2))
      have h123 : Integrable (fun φ : ℤ × ℤ → ℝ =>
          (φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 + (φ (w.1, w.2 + 1)) ^ 2) P :=
        h12.add (hsq_int (w.1, w.2 + 1))
      rw [integral_add (integrable_const C_const) ((h4_int.const_mul (1 / 4 : ℝ)).const_mul ((1 + r ^ 2) / 2)),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_add h123 (hsq_int (w.1, w.2 - 1)),
        integral_add h12 (hsq_int (w.1, w.2 + 1)),
        integral_add (hsq_int (w.1 + 1, w.2)) (hsq_int (w.1 - 1, w.2))]
    calc ∫ φ, z2HeatBathOp κ m_γ μ β θ w (fun ψ => (ψ w) ^ 2) φ ∂P
        ≤ ∫ φ, (C_const + ((1 + r ^ 2) / 2) * ((1 / 4 : ℝ) *
            ((φ (w.1 + 1, w.2)) ^ 2 + (φ (w.1 - 1, w.2)) ^ 2 +
             (φ (w.1, w.2 + 1)) ^ 2 + (φ (w.1, w.2 - 1)) ^ 2))) ∂P := integral_mono hlhs_int hrhs_int hpt
      _ = _ := hrhs_eval
      _ ≤ C_const + ((1 + r ^ 2) / 2) * M := by
          have h4M : (1 / 4 : ℝ) * ((∫ φ, (φ (w.1 + 1, w.2)) ^ 2 ∂P) + (∫ φ, (φ (w.1 - 1, w.2)) ^ 2 ∂P) +
              (∫ φ, (φ (w.1, w.2 + 1)) ^ 2 ∂P) + (∫ φ, (φ (w.1, w.2 - 1)) ^ 2 ∂P)) ≤ M := by
            linarith [hall_le_M (w.1 + 1, w.2), hall_le_M (w.1 - 1, w.2), hall_le_M (w.1, w.2 + 1), hall_le_M (w.1, w.2 - 1)]
          have hnn : 0 ≤ (1 + r ^ 2) / 2 := by positivity
          nlinarith
  have hM_le : M ≤ boxSqBound κ m_γ μ β θ B := by
    have hmem : M ∈ S := Finset.max'_mem S hSne
    rcases Finset.mem_insert.mp hmem with hM_B | hM_V
    · rw [hM_B]; exact le_max_left _ _
    · obtain ⟨w, hw, hwM⟩ := Finset.mem_image.mp hM_V
      have hle := hstep w hw
      rw [hwM] at hle
      have hM_c : M ≤ 2 * C_const / (1 - r ^ 2) := by
        rw [le_div_iff₀ h1mr2]; nlinarith
      exact hM_c.trans (le_max_right _ _)
  exact (hall_le_M z).trans hM_le

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
