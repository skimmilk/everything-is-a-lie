/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeUniqueVacuum

/-!
# Finite-Box Boundary-Condition Gibbs Measures on `ℤ²` and Interior DLR Identity

Constructs the probability-measure properties and exact interior single-site DLR identity for the
finite-box Gibbs specification `latBoxBCMeasure V κ m_γ μ β θ η` defined in `LatticeCosineModel`:

1. **Probability measure & extension (`latBoxBCMeasureExt`):** proves strict positivity and
   integrability of `latBoxBCWeight`, probability normalization of `latBoxBCMeasure`, site-power
   integrability, and defines its pushforward `latBoxBCMeasureExt V κ m_γ μ β θ η` to `ℤ² → ℝ`.
2. **Exact interior single-site DLR identity (`integral_z2HeatBathOp_latBoxBCMeasureExt`):**
   for every interior site `z ∈ V` and every `f ∈ L¹(latBoxBCMeasureExt)`,
   `∫ z2HeatBathOp κ m_γ μ β θ z f ∂P_{V, η} = ∫ f ∂P_{V, η}`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Extend a finite-box field `φ : V → ℝ` to all of `ℤ²` using boundary condition `η`. -/
def extendBoxField (V : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℝ) (φ : V → ℝ) : ℤ × ℤ → ℝ :=
  fun z => if hz : z ∈ V then φ ⟨z, hz⟩ else η z

lemma measurable_extendBoxField (V : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℝ) :
    Measurable (extendBoxField V η) := by
  refine measurable_pi_lambda _ fun z => ?_
  by_cases hz : z ∈ V
  · simp only [extendBoxField, dif_pos hz]; exact measurable_pi_apply (⟨z, hz⟩ : V)
  · simp only [extendBoxField, dif_neg hz]; exact measurable_const

/-- Pushforward of `latBoxBCMeasure V κ m_γ μ β θ η` to `ℤ² → ℝ` with exterior frozen to `η`. -/
def latBoxBCMeasureExt (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    Measure (ℤ × ℤ → ℝ) :=
  (latBoxBCMeasure V κ m_γ μ β θ η).map (extendBoxField V η)

lemma latBoxBCWeight_pos (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) (φ : V → ℝ) :
    0 < latBoxBCWeight V κ m_γ μ β θ η φ := Real.exp_pos _

lemma continuous_latBoxBCWeight (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    Continuous (latBoxBCWeight V κ m_γ μ β θ η) := by
  have hext : ∀ z : ℤ × ℤ, Continuous (fun φ : V → ℝ => extendBoxField V η φ z) := fun z => by
    by_cases hz : z ∈ V
    · simp only [extendBoxField, dif_pos hz]; exact continuous_apply (⟨z, hz⟩ : V)
    · simp only [extendBoxField, dif_neg hz]; exact continuous_const
  unfold latBoxBCWeight latBoxBCAction cosineSitePot
  refine Real.continuous_exp.comp (Continuous.neg (Continuous.add ?_ ?_))
  · refine continuous_const.mul (continuous_finsetSum V fun x _ => continuous_finsetSum (z2Nbrs x) fun y _ => ?_)
    split_ifs
    · exact ((hext x).sub (hext y)).pow 2
    · exact continuous_const.mul (((hext x).sub continuous_const).pow 2)
  · exact continuous_finsetSum Finset.univ fun x _ =>
      (continuous_const.mul ((continuous_apply x).pow 2)).sub
        (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul (continuous_apply x)).sub continuous_const)))

lemma latBoxBCWeight_le_gauss (V : Finset (ℤ × ℤ)) {κ : ℝ} (hκ : 0 ≤ κ) (m_γ μ β θ : ℝ)
    (η : ℤ × ℤ → ℝ) (φ : V → ℝ) :
    latBoxBCWeight V κ m_γ μ β θ η φ ≤
      Real.exp ((V.card : ℝ) * |μ|) * ∏ x : V, Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ x) ^ 2)) := by
  unfold latBoxBCWeight latBoxBCAction
  rw [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hkin_nn : 0 ≤ (κ / 4) * (∑ x ∈ V, ∑ y ∈ z2Nbrs x,
      if y ∈ V then (extendBoxField V η φ x - extendBoxField V η φ y) ^ 2
      else 2 * (extendBoxField V η φ x - η y) ^ 2) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity)
  have hsite : -(∑ x : V, cosineSitePot m_γ μ β θ (φ x)) ≤
      (V.card : ℝ) * |μ| + ∑ x : V, (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ x) ^ 2)) := by
    have h1 : ∑ x : V, (-cosineSitePot m_γ μ β θ (φ x)) ≤
        ∑ x : V, (|μ| + (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ x) ^ 2))) :=
      Finset.sum_le_sum fun x _ => by
        unfold cosineSitePot
        have hcos : μ * Real.cos (β * φ x - θ) ≤ |μ| :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    rw [← Finset.sum_neg_distrib]; exact h1
  change -((κ / 4) * (∑ x ∈ V, ∑ y ∈ z2Nbrs x,
      if y ∈ V then (extendBoxField V η φ x - extendBoxField V η φ y) ^ 2
      else 2 * (extendBoxField V η φ x - η y) ^ 2) + ∑ x : V, cosineSitePot m_γ μ β θ (φ x)) ≤ _
  linarith

lemma integrable_latBoxBCWeight (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    Integrable (latBoxBCWeight V κ m_γ μ β θ η) (volume : Measure (V → ℝ)) := by
  have hdom := (integrable_fintype_prod_real (ι := V)
    (fun _ t => Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * t ^ 2)))
    (fun _ => by
      simpa [mul_assoc] using integrable_exp_neg_mul_sq (show 0 < (1 / 2 : ℝ) * m_γ ^ 2 by positivity))).const_mul
    (Real.exp ((V.card : ℝ) * |μ|))
  refine hdom.mono' (continuous_latBoxBCWeight V κ m_γ μ β θ η).aestronglyMeasurable
    (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (latBoxBCWeight_pos V κ m_γ μ β θ η φ)]
  exact latBoxBCWeight_le_gauss V hκ m_γ μ β θ η φ

lemma latBoxBCZ_pos (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    0 < latBoxBCZ V κ m_γ μ β θ η := by
  unfold latBoxBCZ
  exact integral_pos_of_integrable_nonneg_nonzero (continuous_latBoxBCWeight V κ m_γ μ β θ η)
    (integrable_latBoxBCWeight V hκ hm μ β θ η) (fun φ => (latBoxBCWeight_pos V κ m_γ μ β θ η φ).le)
    (latBoxBCWeight_pos V κ m_γ μ β θ η 0).ne'

lemma isProbabilityMeasure_latBoxBCMeasure (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    IsProbabilityMeasure (latBoxBCMeasure V κ m_γ μ β θ η) := by
  have hZ := latBoxBCZ_pos V hκ hm μ β θ η
  constructor
  unfold latBoxBCMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_latBoxBCWeight V hκ hm μ β θ η).div_const _)
      (Eventually.of_forall fun φ => div_nonneg (latBoxBCWeight_pos V κ m_γ μ β θ η φ).le hZ.le),
    integral_div, show ∫ φ : V → ℝ, latBoxBCWeight V κ m_γ μ β θ η φ = latBoxBCZ V κ m_γ μ β θ η from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

lemma isProbabilityMeasure_latBoxBCMeasureExt (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) :
    IsProbabilityMeasure (latBoxBCMeasureExt V κ m_γ μ β θ η) := by
  have _ := isProbabilityMeasure_latBoxBCMeasure V hκ hm μ β θ η
  unfold latBoxBCMeasureExt
  exact Measure.isProbabilityMeasure_map (measurable_extendBoxField V η).aemeasurable

lemma integrable_abs_pow_latBoxBCMeasure (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) (x : V) (k : ℕ) :
    Integrable (fun φ : V → ℝ => |φ x| ^ k) (latBoxBCMeasure V κ m_γ μ β θ η) := by
  have hZ := latBoxBCZ_pos V hκ hm μ β θ η
  unfold latBoxBCMeasure
  rw [show (fun φ => ENNReal.ofReal (latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η)) =
      fun φ => ((Real.toNNReal (latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η) : ℝ≥0) : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀
      ((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.real_toNNReal.aemeasurable]
  have hg : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * t ^ 2))) volume := by
    simpa [mul_assoc, neg_mul] using integrable_exp_neg_sq_mul_abs_pow (show 0 < (1 / 2 : ℝ) * m_γ ^ 2 by positivity) k
  have hdom := (integrable_fintype_prod_real (ι := V)
    (fun y t => if y = x then |t| ^ k * Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * t ^ 2))
      else Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * t ^ 2)))
    (fun y => by
      split_ifs
      · exact hg
      · simpa [mul_assoc] using integrable_exp_neg_mul_sq (show 0 < (1 / 2 : ℝ) * m_γ ^ 2 by positivity))).const_mul
    (Real.exp ((V.card : ℝ) * |μ|) / latBoxBCZ V κ m_γ μ β θ η)
  refine hdom.mono' ?_ (Eventually.of_forall fun φ => ?_)
  · exact ((((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.real_toNNReal).smul
      ((continuous_abs.pow k).measurable.comp (measurable_pi_apply x))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (latBoxBCWeight_pos V κ m_γ μ β θ η φ).le hZ.le),
      abs_of_nonneg (mul_nonneg (div_nonneg (latBoxBCWeight_pos V κ m_γ μ β θ η φ).le hZ.le) (by positivity))]
    have hprod : (∏ y : V, if y = x then |φ y| ^ k * Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ y) ^ 2))
          else Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ y) ^ 2))) =
        |φ x| ^ k * ∏ y : V, Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ y) ^ 2)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.mul_prod_erase Finset.univ (fun y : V => Real.exp (-((1 / 2 : ℝ) * m_γ ^ 2 * (φ y) ^ 2))) (Finset.mem_univ x)]
      simp only [ite_true]; rw [mul_assoc]; congr 2
      exact Finset.prod_congr rfl fun y hy => if_neg (Finset.mem_erase.mp hy).1
    rw [hprod]
    have hle := latBoxBCWeight_le_gauss V hκ m_γ μ β θ η φ
    have hdiv := div_le_div_of_nonneg_right hle hZ.le
    have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg (φ x)) k)
    refine hmul.trans_eq ?_; ring

lemma integrable_abs_pow_latBoxBCMeasureExt (V : Finset (ℤ × ℤ)) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (k : ℕ) :
    Integrable (fun φ : ℤ × ℤ → ℝ => |φ z| ^ k) (latBoxBCMeasureExt V κ m_γ μ β θ η) := by
  have _ := isProbabilityMeasure_latBoxBCMeasure V hκ hm μ β θ η
  unfold latBoxBCMeasureExt
  rw [integrable_map_measure (g := fun φ : ℤ × ℤ → ℝ => |φ z| ^ k)
    ((continuous_abs.comp (continuous_apply z)).pow k).aestronglyMeasurable
    (measurable_extendBoxField V η).aemeasurable]
  by_cases hz : z ∈ V
  · simpa [Function.comp_def, extendBoxField, dif_pos hz] using
      integrable_abs_pow_latBoxBCMeasure V hκ hm μ β θ η ⟨z, hz⟩ k
  · simp only [Function.comp_def, extendBoxField, dif_neg hz]; exact integrable_const _

/-- Symmetry of the `ℤ²` nearest-neighbor relation. -/
private lemma mem_z2Nbrs_comm {x y : ℤ × ℤ} : y ∈ z2Nbrs x ↔ x ∈ z2Nbrs y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  unfold z2Nbrs; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- Exact single-site update decomposition of `latBoxBCAction` at an interior site `z ∈ V`. -/
private lemma latBoxBCAction_update_split (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ)
    {z : ℤ × ℤ} (hz : z ∈ V) (φ : V → ℝ) (t : ℝ) :
    latBoxBCAction V κ m_γ μ β θ η (Function.update φ ⟨z, hz⟩ t) -
      latBoxBCAction V κ m_γ μ β θ η (Function.update φ ⟨z, hz⟩ 0) =
      siteQuadCosW κ m_γ μ β θ t - siteQuadCosW κ m_γ μ β θ 0 -
        κ * (extendBoxField V η (Function.update φ ⟨z, hz⟩ 0) (z.1 + 1, z.2) +
             extendBoxField V η (Function.update φ ⟨z, hz⟩ 0) (z.1 - 1, z.2) +
             extendBoxField V η (Function.update φ ⟨z, hz⟩ 0) (z.1, z.2 + 1) +
             extendBoxField V η (Function.update φ ⟨z, hz⟩ 0) (z.1, z.2 - 1)) * t := by
  let u : ℤ × ℤ → ℝ := extendBoxField V η (Function.update φ ⟨z, hz⟩ 0)
  let v : ℤ × ℤ → ℝ := extendBoxField V η (Function.update φ ⟨z, hz⟩ t)
  have hu_z : u z = 0 := by simp [u, extendBoxField, dif_pos hz]
  have hv_z : v z = t := by simp [v, extendBoxField, dif_pos hz]
  have hvu_ne : ∀ w : ℤ × ℤ, w ≠ z → v w = u w := fun w hw => by
    by_cases hwV : w ∈ V
    · simp only [v, u, extendBoxField, dif_pos hwV]
      have hne : (⟨w, hwV⟩ : V) ≠ ⟨z, hz⟩ := fun h => hw (congrArg Subtype.val h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    · simp only [v, u, extendBoxField, dif_neg hwV]
  have hu_out : ∀ w : ℤ × ℤ, w ∉ V → u w = η w := fun w hw => by simp [u, extendBoxField, dif_neg hw]
  have hz_not_nbr : z ∉ z2Nbrs z := by
    unfold z2Nbrs; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> (dsimp at h1 h2; omega)
  have hpot : (∑ x : V, cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ t x)) -
      (∑ x : V, cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ 0 x)) =
      cosineSitePot m_γ μ β θ t - cosineSitePot m_γ μ β θ 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨z, hz⟩)]
    simp only [Function.update_self]
    have h0 : ∑ x ∈ Finset.univ.erase (⟨z, hz⟩ : V),
        (cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ t x) -
         cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ 0 x)) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hx).1, Function.update_of_ne (Finset.mem_erase.mp hx).1, sub_self]
    rw [h0, add_zero]
  have hkin : (∑ x ∈ V, ∑ y ∈ z2Nbrs x, if y ∈ V then (v x - v y) ^ 2 else 2 * (v x - η y) ^ 2) -
      (∑ x ∈ V, ∑ y ∈ z2Nbrs x, if y ∈ V then (u x - u y) ^ 2 else 2 * (u x - η y) ^ 2) =
      2 * ∑ y ∈ z2Nbrs z, (t ^ 2 - 2 * u y * t) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase V _ hz]
    have hpart1 : (∑ y ∈ z2Nbrs z, if y ∈ V then (v z - v y) ^ 2 else 2 * (v z - η y) ^ 2) -
        (∑ y ∈ z2Nbrs z, if y ∈ V then (u z - u y) ^ 2 else 2 * (u z - η y) ^ 2) =
        ∑ y ∈ z2Nbrs z, if y ∈ V then t ^ 2 - 2 * u y * t else 2 * (t ^ 2 - 2 * u y * t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyz : y ≠ z := fun h => hz_not_nbr (h ▸ hy)
      rw [hv_z, hu_z, hvu_ne y hyz]
      by_cases hyV : y ∈ V
      · simp only [if_pos hyV]; ring
      · simp only [if_neg hyV, hu_out y hyV]; ring
    have hpart2 : ∑ x ∈ V.erase z,
        ((∑ y ∈ z2Nbrs x, if y ∈ V then (v x - v y) ^ 2 else 2 * (v x - η y) ^ 2) -
         (∑ y ∈ z2Nbrs x, if y ∈ V then (u x - u y) ^ 2 else 2 * (u x - η y) ^ 2)) =
        ∑ y ∈ z2Nbrs z, if y ∈ V then t ^ 2 - 2 * u y * t else 0 := by
      have hterm : ∀ x ∈ V.erase z,
          (∑ y ∈ z2Nbrs x, if y ∈ V then (v x - v y) ^ 2 else 2 * (v x - η y) ^ 2) -
          (∑ y ∈ z2Nbrs x, if y ∈ V then (u x - u y) ^ 2 else 2 * (u x - η y) ^ 2) =
          if x ∈ z2Nbrs z then t ^ 2 - 2 * u x * t else 0 := fun x hx => by
        have hxz : x ≠ z := (Finset.mem_erase.mp hx).1
        rw [← Finset.sum_sub_distrib]
        by_cases hxn : x ∈ z2Nbrs z
        · have hzx : z ∈ z2Nbrs x := mem_z2Nbrs_comm.mp hxn
          rw [if_pos hxn, ← Finset.add_sum_erase (z2Nbrs x) _ hzx]
          have h0 : ∑ y ∈ (z2Nbrs x).erase z,
              ((if y ∈ V then (v x - v y) ^ 2 else 2 * (v x - η y) ^ 2) -
               (if y ∈ V then (u x - u y) ^ 2 else 2 * (u x - η y) ^ 2)) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              rw [hvu_ne x hxz, hvu_ne y (Finset.mem_erase.mp hy).1, sub_self]
          rw [h0, add_zero, if_pos hz, if_pos hz, hvu_ne x hxz, hv_z, hu_z]; ring
        · rw [if_neg hxn]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hyz : y ≠ z := fun h => hxn (mem_z2Nbrs_comm.mp (h ▸ hy))
          rw [hvu_ne x hxz, hvu_ne y hyz, sub_self]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyV⟩, hyn⟩; exact ⟨hyn, hyV⟩
      · rintro ⟨hyn, hyV⟩; exact ⟨⟨fun h => hz_not_nbr (h ▸ hyn), hyV⟩, hyn⟩
    rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hnbr_sum : ∑ y ∈ z2Nbrs z, (t ^ 2 - 2 * u y * t) =
      4 * t ^ 2 - 2 * (u (z.1 + 1, z.2) + u (z.1 - 1, z.2) + u (z.1, z.2 + 1) + u (z.1, z.2 - 1)) * t := by
    unfold z2Nbrs
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega), Finset.sum_singleton]; ring
  unfold latBoxBCAction siteQuadCosW
  change ((κ / 4) * (∑ x ∈ V, ∑ y ∈ z2Nbrs x, if y ∈ V then (v x - v y) ^ 2 else 2 * (v x - η y) ^ 2) +
      ∑ x : V, cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ t x)) -
    ((κ / 4) * (∑ x ∈ V, ∑ y ∈ z2Nbrs x, if y ∈ V then (u x - u y) ^ 2 else 2 * (u x - η y) ^ 2) +
      ∑ x : V, cosineSitePot m_γ μ β θ (Function.update φ ⟨z, hz⟩ 0 x)) = _
  have hkin' := hkin; rw [hnbr_sum] at hkin'
  linear_combination (κ / 4) * hkin' + hpot

/-- **Exact Single-Site Interior DLR Equation for `latBoxBCMeasureExt`:**
for every `z ∈ V` and every `f ∈ L¹(latBoxBCMeasureExt V κ m_γ μ β θ η)`,
`∫ z2HeatBathOp κ m_γ μ β θ z f ∂P_{V, η} = ∫ f ∂P_{V, η}`. -/
theorem integral_z2HeatBathOp_latBoxBCMeasureExt {V : Finset (ℤ × ℤ)} {κ m_γ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ : ℝ) (η : ℤ × ℤ → ℝ) {z : ℤ × ℤ} (hz : z ∈ V)
    {f : (ℤ × ℤ → ℝ) → ℝ} (hf : Integrable f (latBoxBCMeasureExt V κ m_γ μ β θ η)) :
    ∫ φ : ℤ × ℤ → ℝ, z2HeatBathOp κ m_γ μ β θ z f φ ∂latBoxBCMeasureExt V κ m_γ μ β θ η =
      ∫ φ : ℤ × ℤ → ℝ, f φ ∂latBoxBCMeasureExt V κ m_γ μ β θ η := by
  have hZ := latBoxBCZ_pos V hκ hm μ β θ η
  let zV : V := ⟨z, hz⟩
  let g : (V → ℝ) → ℝ := fun φ => f (extendBoxField V η φ)
  have hg_int : Integrable g (latBoxBCMeasure V κ m_γ μ β θ η) := by
    unfold latBoxBCMeasureExt at hf
    exact (integrable_map_measure hf.aestronglyMeasurable (measurable_extendBoxField V η).aemeasurable).mp hf
  let sp : (V → ℝ) ≃ᵐ ℝ × ({w : V // ¬ w = zV} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun w => w = zV)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {w : V // w = zV} ℝ) (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving sp (volume : Measure (V → ℝ)) (volume.prod volume) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun w => w = zV))
        (volume : Measure (V → ℝ))
        ((volume : Measure ({w : V // w = zV} → ℝ)).prod (volume : Measure ({w : V // ¬ w = zV} → ℝ))) := by
      convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : V => ℝ) (fun w => w = zV)
      · rfl
      · convert (Measure.volume_eq_prod ({w : V // w = zV} → ℝ) ({w : V // ¬ w = zV} → ℝ)).symm
    exact ((MeasureTheory.volume_preserving_funUnique {w : V // w = zV} ℝ).prod (MeasurePreserving.id _)).comp h1
  have hsp_upd : ∀ (t : ℝ) (ψ : {w : V // ¬ w = zV} → ℝ),
      sp.symm (t, ψ) = Function.update (sp.symm (0, ψ)) zV t := fun t ψ => by
    funext w; by_cases hw : w = zV
    · subst hw; simp [sp, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique, MeasurableEquiv.prodCongr]
    · simp [sp, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique, MeasurableEquiv.prodCongr, hw]
  have hext_upd : ∀ (t : ℝ) (ψ : {w : V // ¬ w = zV} → ℝ),
      extendBoxField V η (sp.symm (t, ψ)) = Function.update (extendBoxField V η (sp.symm (0, ψ))) z t := fun t ψ => by
    funext w; by_cases hw : w = z
    · subst hw; simp [extendBoxField, dif_pos hz, hsp_upd t ψ, zV]
    · rw [Function.update_of_ne hw]
      by_cases hwV : w ∈ V
      · simp only [extendBoxField, dif_pos hwV, hsp_upd t ψ]
        exact Function.update_of_ne (fun h => hw (congrArg Subtype.val h)) _ _
      · simp [extendBoxField, dif_neg hwV]
  let nbrH : (V → ℝ) → ℝ := fun φ =>
    κ * (extendBoxField V η φ (z.1 + 1, z.2) + extendBoxField V η φ (z.1 - 1, z.2) +
         extendBoxField V η φ (z.1, z.2 + 1) + extendBoxField V η φ (z.1, z.2 - 1))
  have hwt_split : ∀ (t : ℝ) (ψ : {w : V // ¬ w = zV} → ℝ),
      latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) =
        siteTiltWeight κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) t *
          (latBoxBCWeight V κ m_γ μ β θ η (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0)) := fun t ψ => by
    unfold latBoxBCWeight siteTiltWeight
    have hact := latBoxBCAction_update_split V κ m_γ μ β θ η hz (sp.symm (0, ψ)) t
    have h0 : Function.update (sp.symm (0, ψ)) ⟨z, hz⟩ 0 = sp.symm (0, ψ) := (hsp_upd 0 ψ).symm
    rw [h0] at hact
    rw [hsp_upd t ψ, ← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp only [zV, nbrH] at hact ⊢; linarith
  have hhb_indep : ∀ (t : ℝ) (ψ : {w : V // ¬ w = zV} → ℝ),
      z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ))) =
        siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) (nbrH (sp.symm (0, ψ))) := fun t ψ => by
    unfold z2HeatBathOp
    have hn : κ * (extendBoxField V η (sp.symm (t, ψ)) (z.1 + 1, z.2) +
        extendBoxField V η (sp.symm (t, ψ)) (z.1 - 1, z.2) +
        extendBoxField V η (sp.symm (t, ψ)) (z.1, z.2 + 1) +
        extendBoxField V η (sp.symm (t, ψ)) (z.1, z.2 - 1)) = nbrH (sp.symm (0, ψ)) := by
      dsimp only [nbrH]; simp only [hext_upd t ψ]
      rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega),
        Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega),
        Function.update_of_ne (by intro h; have := congrArg Prod.snd h; omega),
        Function.update_of_ne (by intro h; have := congrArg Prod.snd h; omega)]
    rw [hn]; congr 1; funext s
    dsimp only [g]; rw [hext_upd t ψ, Function.update_idem, ← hext_upd s ψ]
  have hmap_rhs : ∫ φ, f φ ∂latBoxBCMeasureExt V κ m_γ μ β θ η =
      ∫ φ, g φ ∂latBoxBCMeasure V κ m_γ μ β θ η := by
    unfold latBoxBCMeasureExt
    exact integral_map (measurable_extendBoxField V η).aemeasurable hf.aestronglyMeasurable
  have hf_vol : Integrable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
      latBoxBCWeight V κ m_γ μ β θ η (sp.symm p) / latBoxBCZ V κ m_γ μ β θ η * g (sp.symm p))
      (volume.prod volume) := by
    unfold latBoxBCMeasure at hg_int
    rw [show (fun φ => ENNReal.ofReal (latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η)) =
        fun φ => ((Real.toNNReal (latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η) : ℝ≥0) : ℝ≥0∞) from rfl,
      integrable_withDensity_iff_integrable_smul₀
        ((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.real_toNNReal.aemeasurable] at hg_int
    have h1 : Integrable (fun φ : V → ℝ =>
        latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η * g φ) volume :=
      hg_int.congr (Eventually.of_forall fun φ => by
        dsimp only
        rw [NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ (div_nonneg (latBoxBCWeight_pos V κ m_γ μ β θ η φ).le hZ.le)])
    exact hmp.symm.integrable_comp_emb sp.symm.measurableEmbedding |>.mpr h1
  have hmeas_hb : AEStronglyMeasurable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
      latBoxBCWeight V κ m_γ μ β θ η (sp.symm p) / latBoxBCZ V κ m_γ μ β θ η *
        z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm p))) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
        latBoxBCWeight V κ m_γ μ β θ η (sp.symm p) / latBoxBCZ V κ m_γ μ β θ η) (volume.prod volume) :=
      (((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.comp sp.symm.measurable).aestronglyMeasurable
    have hker : AEStronglyMeasurable (fun q : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
        g (sp.symm q) * siteTiltDensity κ m_γ μ β θ (nbrH (sp.symm (0, q.2))) q.1) (volume.prod volume) := by
      have hg_m : AEStronglyMeasurable (fun q : ℝ × ({w : V // ¬ w = zV} → ℝ) => g (sp.symm q)) (volume.prod volume) := by
        have hpos : ∀ q, 0 < latBoxBCWeight V κ m_γ μ β θ η (sp.symm q) / latBoxBCZ V κ m_γ μ β θ η :=
          fun q => div_pos (latBoxBCWeight_pos V κ m_γ μ β θ η (sp.symm q)) hZ
        have hinv : AEStronglyMeasurable (fun q : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
            (latBoxBCWeight V κ m_γ μ β θ η (sp.symm q) / latBoxBCZ V κ m_γ μ β θ η)⁻¹) (volume.prod volume) :=
          (((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.inv.comp sp.symm.measurable).aestronglyMeasurable
        refine (hinv.mul hf_vol.aestronglyMeasurable).congr (Eventually.of_forall fun q => ?_)
        rw [Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀ (hpos q).ne', one_mul]
      have hh_m : Measurable (fun ψ : {w : V // ¬ w = zV} → ℝ => nbrH (sp.symm (0, ψ))) := by
        have he : ∀ w : ℤ × ℤ, Measurable (fun ψ : {w : V // ¬ w = zV} → ℝ => extendBoxField V η (sp.symm (0, ψ)) w) :=
          fun w => (measurable_pi_apply w).comp ((measurable_extendBoxField V η).comp
            (sp.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        unfold nbrH; exact measurable_const.mul ((((he _).add (he _)).add (he _)).add (he _))
      have hw_m : Measurable (fun q : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
          siteTiltWeight κ m_γ μ β θ (nbrH (sp.symm (0, q.2))) q.1) := by
        unfold siteTiltWeight siteQuadCosW cosineSitePot
        exact Real.continuous_exp.measurable.comp
          ((((measurable_const.mul (measurable_fst.pow_const 2)).add
            ((measurable_const.mul (measurable_fst.pow_const 2)).sub
              (measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_fst).sub measurable_const))))).neg).add
            ((hh_m.comp measurable_snd).mul measurable_fst))
      have hZ_m : StronglyMeasurable (fun ψ : {w : V // ¬ w = zV} → ℝ =>
          siteTiltZ κ m_γ μ β θ (nbrH (sp.symm (0, ψ)))) :=
        StronglyMeasurable.integral_prod_left hw_m.stronglyMeasurable
      exact hg_m.mul (hw_m.div (hZ_m.measurable.comp measurable_snd)).aestronglyMeasurable
    have hint_m : AEStronglyMeasurable (fun ψ : {w : V // ¬ w = zV} → ℝ =>
        siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) (nbrH (sp.symm (0, ψ)))) volume := by
      have hae_swap : ∀ᵐ ψ : {w : V // ¬ w = zV} → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
          hker.mk _ (t, ψ) = g (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) t :=
        Measure.ae_ae_of_ae_prod (μ := (volume : Measure ({w : V // ¬ w = zV} → ℝ))) (ν := (volume : Measure ℝ))
          ((Measure.measurePreserving_swap (μ := (volume : Measure ({w : V // ¬ w = zV} → ℝ)))
            (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hker.ae_eq_mk.symm)
      refine (StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ)) (f := fun t ψ => hker.mk _ (t, ψ))
        hker.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
      filter_upwards [hae_swap] with ψ hψ
      exact integral_congr_ae hψ
    exact h1.mul (hint_m.comp_snd.congr (Eventually.of_forall fun p => (hhb_indep p.1 p.2).symm))
  have hnorm_le : ∀ ψ : {w : V // ¬ w = zV} → ℝ,
      ∫ t : ℝ, ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
          z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))‖ ≤
        ∫ t : ℝ, ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η * g (sp.symm (t, ψ))‖ := fun ψ => by
    let h := nbrH (sp.symm (0, ψ))
    let C := latBoxBCWeight V κ m_γ μ β θ η (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) / latBoxBCZ V κ m_γ μ β θ η
    have hC_pos : 0 < C := div_pos (mul_pos (latBoxBCWeight_pos V κ m_γ μ β θ η _) (Real.exp_pos _)) hZ
    have hZh := siteTiltZ_pos hκ hm μ β θ h
    have hlhs : (fun t : ℝ => ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
          z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))‖) =
        fun t => (C * |siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) h|) * siteTiltWeight κ m_γ μ β θ h t :=
      funext fun t => by
        have hw_pos : 0 < siteTiltWeight κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) t := Real.exp_pos _
        rw [hhb_indep t ψ, hwt_split t ψ, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (mul_pos hw_pos (mul_pos (latBoxBCWeight_pos V κ m_γ μ β θ η _) (Real.exp_pos _))) hZ)]
        dsimp [C, h]; ring
    have hrhs : (fun t : ℝ => ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η * g (sp.symm (t, ψ))‖) =
        fun t => (C * siteTiltZ κ m_γ μ β θ h) * (|g (sp.symm (t, ψ))| * siteTiltDensity κ m_γ μ β θ h t) :=
      funext fun t => by
        have hw_pos : 0 < siteTiltWeight κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) t := Real.exp_pos _
        rw [hwt_split t ψ, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (mul_pos hw_pos (mul_pos (latBoxBCWeight_pos V κ m_γ μ β θ η _) (Real.exp_pos _))) hZ)]
        have hZh' : siteTiltZ κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) ≠ 0 := hZh.ne'
        unfold siteTiltDensity; dsimp [C, h]; field_simp [hZh', hZ.ne']
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul]
    have htri : |siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) h| ≤
        ∫ t : ℝ, |g (sp.symm (t, ψ))| * siteTiltDensity κ m_γ μ β θ h t := by
      unfold siteTiltExpect
      simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (fun t => g (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t)).trans_eq
        (integral_congr_ae (Eventually.of_forall fun t => by
          dsimp only; have hd_pos : 0 < siteTiltDensity κ m_γ μ β θ h t := div_pos (Real.exp_pos _) hZh
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd_pos]))
    have hmul := mul_le_mul_of_nonneg_left htri (mul_pos hC_pos hZh).le
    refine le_trans (le_of_eq ?_) hmul; unfold siteTiltZ; ring
  have hhb_prod : Integrable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
      latBoxBCWeight V κ m_γ μ β θ η (sp.symm p) / latBoxBCZ V κ m_γ μ β θ η *
        z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm p))) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas_hb]
    have hfv := (integrable_prod_iff' hf_vol.aestronglyMeasurable).mp hf_vol
    refine ⟨Eventually.of_forall fun ψ => ?_, ?_⟩
    · have heq : (fun t : ℝ => latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
            z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))) =
          fun t => (latBoxBCWeight V κ m_γ μ β θ η (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) /
              latBoxBCZ V κ m_γ μ β θ η * siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) (nbrH (sp.symm (0, ψ)))) *
            siteTiltWeight κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) t :=
        funext fun t => by rw [hhb_indep t ψ, hwt_split t ψ]; ring
      rw [heq]; exact (integrable_siteTiltWeight hκ hm μ β θ _).const_mul _
    · have hnm : AEStronglyMeasurable (fun ψ : {w : V // ¬ w = zV} → ℝ =>
          ∫ t : ℝ, ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
            z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))‖) volume := by
        have hae_swap : ∀ᵐ ψ : {w : V // ¬ w = zV} → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
            hmeas_hb.norm.mk _ (t, ψ) = ‖latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
              z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))‖ :=
          Measure.ae_ae_of_ae_prod (μ := (volume : Measure ({w : V // ¬ w = zV} → ℝ))) (ν := (volume : Measure ℝ))
            ((Measure.measurePreserving_swap (μ := (volume : Measure ({w : V // ¬ w = zV} → ℝ)))
              (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hmeas_hb.norm.ae_eq_mk.symm)
        refine (StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ)) (f := fun t ψ => hmeas_hb.norm.mk _ (t, ψ))
          hmeas_hb.norm.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
        filter_upwards [hae_swap] with ψ hψ
        exact integral_congr_ae hψ
      exact hfv.2.mono' hnm (Eventually.of_forall fun ψ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hnorm_le ψ)
  have hhb_aem : AEStronglyMeasurable (z2HeatBathOp κ m_γ μ β θ z f) (latBoxBCMeasureExt V κ m_γ μ β θ η) := by
    have hcomp_m : AEStronglyMeasurable (fun φ : V → ℝ =>
        z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η φ)) (latBoxBCMeasure V κ m_γ μ β θ η) := by
      have hvol_m : AEStronglyMeasurable (fun φ : V → ℝ =>
          z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η φ)) volume := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
            z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm p))) (volume.prod volume) := by
          have hwt_inv : AEStronglyMeasurable (fun p : ℝ × ({w : V // ¬ w = zV} → ℝ) =>
              (latBoxBCWeight V κ m_γ μ β θ η (sp.symm p) / latBoxBCZ V κ m_γ μ β θ η)⁻¹) (volume.prod volume) :=
            (((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.inv.comp sp.symm.measurable).aestronglyMeasurable
          refine (hwt_inv.mul hmeas_hb).congr (Eventually.of_forall fun p => ?_)
          rw [Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀ (div_pos (latBoxBCWeight_pos V κ m_γ μ β θ η _) hZ).ne', one_mul]
        exact (h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr
          (Eventually.of_forall fun φ => by simp)
      exact hvol_m.mono_ac (withDensity_absolutelyContinuous _ _)
    unfold latBoxBCMeasureExt
    have hemb : MeasurableEmbedding (extendBoxField V η) := by
      refine ⟨fun φ₁ φ₂ heq => funext fun x => ?_, measurable_extendBoxField V η, fun s hs => ?_⟩
      · have := congrFun heq x.1; simpa [extendBoxField, dif_pos x.2] using this
      · let proj : (ℤ × ℤ → ℝ) → (V → ℝ) := fun ψ x => ψ x.1
        have hproj_m : Measurable proj := measurable_pi_lambda _ fun x => measurable_pi_apply x.1
        have himg : extendBoxField V η '' s = proj ⁻¹' s ∩ ⋂ w ∈ ({w : ℤ × ℤ | w ∉ V} : Set (ℤ × ℤ)), {ψ : ℤ × ℤ → ℝ | ψ w = η w} := by
          ext ψ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨φ, hφ, rfl⟩
            refine ⟨by convert hφ; funext x; simp [proj, extendBoxField], fun w hw => by simp [extendBoxField, dif_neg hw]⟩
          · rintro ⟨hp, hout⟩
            refine ⟨proj ψ, hp, funext fun w => ?_⟩
            by_cases hw : w ∈ V
            · simp [extendBoxField, dif_pos hw, proj]
            · simp [extendBoxField, dif_neg hw, hout w hw]
        rw [himg]
        exact (hproj_m hs).inter (MeasurableSet.biInter (Set.to_countable _) fun w _ =>
          measurableSet_eq_fun (measurable_pi_apply w) measurable_const)
    exact hemb.aestronglyMeasurable_map_iff.mpr hcomp_m
  have hmap_lhs : ∫ φ, z2HeatBathOp κ m_γ μ β θ z f φ ∂latBoxBCMeasureExt V κ m_γ μ β θ η =
      ∫ φ, z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η φ) ∂latBoxBCMeasure V κ m_γ μ β θ η := by
    unfold latBoxBCMeasureExt
    exact integral_map (measurable_extendBoxField V η).aemeasurable hhb_aem
  rw [hmap_lhs, hmap_rhs]
  unfold latBoxBCMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
      (((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (((continuous_latBoxBCWeight V κ m_γ μ β θ η).div_const _).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (latBoxBCWeight_pos V κ m_γ μ β θ η _).le hZ.le)]
  rw [← hmp.symm.integral_comp' (f := sp.symm), ← hmp.symm.integral_comp' (f := sp.symm),
    integral_prod_symm _ hhb_prod, integral_prod_symm _ hf_vol]
  refine integral_congr_ae (Eventually.of_forall fun ψ => ?_)
  let h := nbrH (sp.symm (0, ψ))
  let C := latBoxBCWeight V κ m_γ μ β θ η (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) / latBoxBCZ V κ m_γ μ β θ η
  have hZh := siteTiltZ_pos hκ hm μ β θ h
  have hlhs : ∫ t : ℝ, latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
        z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ))) =
      C * siteTiltZ κ m_γ μ β θ h * siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) h := by
    have heq : (fun t : ℝ => latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
          z2HeatBathOp κ m_γ μ β θ z f (extendBoxField V η (sp.symm (t, ψ)))) =
        fun t => (C * siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) h) * siteTiltWeight κ m_γ μ β θ h t :=
      funext fun t => by rw [hhb_indep t ψ, hwt_split t ψ]; dsimp [C, h]; ring
    rw [heq, integral_const_mul]; unfold siteTiltZ; ring
  have hrhs : ∫ t : ℝ, latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
        g (sp.symm (t, ψ)) =
      C * siteTiltZ κ m_γ μ β θ h * siteTiltExpect κ m_γ μ β θ (fun s => g (sp.symm (s, ψ))) h := by
    unfold siteTiltExpect
    have heq : (fun t : ℝ => latBoxBCWeight V κ m_γ μ β θ η (sp.symm (t, ψ)) / latBoxBCZ V κ m_γ μ β θ η *
          g (sp.symm (t, ψ))) =
        fun t => (C * siteTiltZ κ m_γ μ β θ h) * (g (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t) :=
      funext fun t => by
        have hZh' : siteTiltZ κ m_γ μ β θ (nbrH (sp.symm (0, ψ))) ≠ 0 := hZh.ne'
        rw [hwt_split t ψ]; unfold siteTiltDensity; dsimp [C, h]; field_simp [hZh', hZ.ne']
    rw [heq, integral_const_mul]
  dsimp only; rw [hlhs, hrhs]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
