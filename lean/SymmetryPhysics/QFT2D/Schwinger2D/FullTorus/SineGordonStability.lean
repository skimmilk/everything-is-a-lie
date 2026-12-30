/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonRiemann

/-!
# Uniform Subcritical (`β² < 4π`) Exponential Moment Stability on `T²`

Establishes the uniform UV-cutoff exponential moment bound for the heat-kernel regulated
sine-Gordon interaction `sineGordonHeatCutoff m δ N β θ` across the entire subcritical regime
`0 ≤ β² < 4π` and all couplings `μ, θ ∈ ℝ`:

1. **Quarter-Square Uniform Exponential Bound (`integral_exp_quarterSquare_wickCosineHeat_le`):**
   combines `integral_exp_grid_wickCosineHeat_le_neutral`, `sum_neutral_exp_sgDomBigKernel_le`,
   and `integral_quarterSquare_sgPairKernel_le` in the Riemann-sum limit `L → ∞` to obtain an
   explicit bound independent of `δ ∈ (0, 1]`, `N : ℕ`, `θ ∈ ℝ`, and `shift : ℝ²`.
2. **16-Square Subdivision & Headline Stability Theorem (`exists_uniform_exp_moment_bound_sineGordon`):**
   partitions `unitSquare = [0, 1]²` into 16 translated copies of `quarterSquare` and applies the
   exact 16-term AM-GM inequality `∏_{k : Fin 16} a_k ≤ (1/16) ∑_k a_k^{16}` to prove
   `∫ exp(μ · sineGordonHeatCutoff m δ N β θ ω) ∂gffMeasure m hm ≤ M` uniformly for all
   `δ ∈ (0, 1]`, `N : ℕ`, and `θ ∈ ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Uniform Quarter-Square Exponential Moment Bound -/

private lemma continuous_wickCosineHeat (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    Continuous (wickCosineHeat m δ N β θ ω) := by
  unfold wickCosineHeat heatFieldCutoff
  refine continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul ?_).add continuous_const))
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  unfold fourierBasis2D; split_ifs <;> fun_prop

private lemma measurable_wickCosineHeat_eval (m δ : ℝ) (N : ℕ) (β θ : ℝ) (x : ℝ × ℝ) :
    Measurable (fun ω : GFFSample => wickCosineHeat m δ N β θ ω x) := by
  unfold wickCosineHeat heatFieldCutoff
  refine measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul ?_).add measurable_const))
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_const.mul (measurable_pi_apply k)).mul measurable_const)

private lemma measurable_quarterSquare_wickCosineHeat (m δ : ℝ) (N : ℕ) (β θ : ℝ) (shift : ℝ × ℝ) :
    Measurable (fun ω => ∫ x in quarterSquare, wickCosineHeat m δ N β θ ω (x + shift)) :=
  measurable_of_tendsto_metrizable
    (fun L => Finset.measurable_sum _ fun q _ => measurable_const.mul
      (measurable_wickCosineHeat_eval m δ N β θ (gridPt (L + 1) q + shift)))
    (tendsto_pi_nhds.mpr fun ω => tendsto_quarterSquare_riemannSum
      ((continuous_wickCosineHeat m δ N β θ ω).comp (continuous_id.add continuous_const)))

private lemma quarterSquare_grid_exp_le {m β μ M_plus : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (hdiag : ∀ x ∈ quarterSquare, sgDomPlusKernel m x x ≤ M_plus)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (θ : ℝ) (shift : ℝ × ℝ) (L : ℕ)
    (hJL : ∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * gridWt (L + 1) *
          sgPairKernel δ (β ^ 2 / (4 * Real.pi)) (gridPt (L + 1) a) (gridPt (L + 1) b) ≤
        sgPairIntBound (β ^ 2 / (4 * Real.pi)) + 1) :
    let α : ℝ := β ^ 2 / (4 * Real.pi)
    let C_q : ℝ := |μ| ^ 2 * Real.exp (β ^ 2 * M_plus) * (sgPairIntBound α + 1)
    ∫ ω, Real.exp (μ * ∑ p : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * wickCosineHeat m δ N β θ ω (gridPt (L + 1) p + shift)) ∂gffMeasure m hm ≤
      4 * ∑' n : ℕ, ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C_q ^ n := by
  intro α C_q
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; exact hβ
  have hC_q_nn : 0 ≤ C_q := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (by linarith [sgPairIntBound_pos hα_lt])
  have hsum_q := summable_sg_stability_series hα_lt hC_q_nn
  let e : Fin ((L + 1) * (L + 1)) ≃ Fin (L + 1) × Fin (L + 1) := finProdFinEquiv.symm
  let pts : Fin ((L + 1) * (L + 1)) → ℝ × ℝ := fun i => gridPt (L + 1) (e i)
  let wt : Fin ((L + 1) * (L + 1)) → ℝ := fun _ => gridWt (L + 1)
  have hS_rew : ∀ ω, (∑ p : Fin (L + 1) × Fin (L + 1),
      gridWt (L + 1) * wickCosineHeat m δ N β θ ω (gridPt (L + 1) p + shift)) =
      ∑ i : Fin ((L + 1) * (L + 1)), wt i * wickCosineHeat m δ N β θ ω (pts i + shift) :=
    fun ω => (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have hJ_rew : (∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
      gridWt (L + 1) * gridWt (L + 1) * sgPairKernel δ α (gridPt (L + 1) a) (gridPt (L + 1) b)) =
      ∑ a : Fin ((L + 1) * (L + 1)), ∑ b : Fin ((L + 1) * (L + 1)),
        wt a * wt b * sgPairKernel δ α (pts a) (pts b) := by
    dsimp [wt, pts]
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun _ _ => (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have hgb := integral_exp_grid_wickCosineHeat_le_neutral hm hδ hδ1 N β θ μ shift
    pts (fun i => gridPt_mem_quarterSquare (e i)) wt (fun _ => gridWt_nonneg _)
  simp_rw [← hS_rew] at hgb
  refine hgb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hterm_le : ∀ n : ℕ,
      (|μ| ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
        ∑ I : Fin n → Fin ((L + 1) * (L + 1)), ∑ J' : Fin n → Fin ((L + 1) * (L + 1)),
          (∏ r : Fin n, wt (I r) * wt (J' r)) *
            Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J'))) ≤
      ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C_q ^ n := fun n => by
    have hcb := sum_neutral_exp_sgDomBigKernel_le (n := n) hm hδ hδ1 hβ hdiag pts
      (fun i => gridPt_mem_quarterSquare (e i)) wt (fun _ => gridWt_nonneg _)
    dsimp only at hcb; rw [← hJ_rew] at hcb
    have hJ_nn : 0 ≤ ∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * gridWt (L + 1) * sgPairKernel δ α (gridPt (L + 1) a) (gridPt (L + 1) b) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (gridWt_nonneg _) (gridWt_nonneg _)) (sgPairKernel_nonneg _ _ _ _)
    have hpow_le : (Real.exp (β ^ 2 * M_plus) * ∑ a : Fin (L + 1) × Fin (L + 1),
          ∑ b : Fin (L + 1) × Fin (L + 1), gridWt (L + 1) * gridWt (L + 1) *
            sgPairKernel δ α (gridPt (L + 1) a) (gridPt (L + 1) b)) ^ n ≤
        (Real.exp (β ^ 2 * M_plus) * (sgPairIntBound α + 1)) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hJ_nn)
        (mul_le_mul_of_nonneg_left hJL (Real.exp_pos _).le) n
    have hstep := mul_le_mul_of_nonneg_left (hcb.trans (mul_le_mul_of_nonneg_left hpow_le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (by positivity : 0 ≤ |μ| ^ (2 * n) / ((n.factorial : ℝ) ^ 2))
    refine hstep.trans_eq ?_
    rw [pow_mul, show C_q ^ n = (|μ| ^ 2) ^ n * (Real.exp (β ^ 2 * M_plus) * (sgPairIntBound α + 1)) ^ n by
      dsimp [C_q]; rw [mul_assoc, mul_pow]]
    ring
  have hnn_lhs : ∀ n : ℕ, 0 ≤ (|μ| ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
      ∑ I : Fin n → Fin ((L + 1) * (L + 1)), ∑ J' : Fin n → Fin ((L + 1) * (L + 1)),
        (∏ r : Fin n, wt (I r) * wt (J' r)) *
          Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J'))) := fun n =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (gridWt_nonneg _) (gridWt_nonneg _)) (Real.exp_pos _).le)
  exact (Summable.of_nonneg_of_le hnn_lhs hterm_le hsum_q).tsum_le_tsum hterm_le hsum_q

private lemma tendsto_integral_exp_grid_wickCosineHeat {m : ℝ} (hm : 0 < m)
    (δ : ℝ) (N : ℕ) (β θ μ : ℝ) (shift : ℝ × ℝ) :
    Tendsto (fun L : ℕ => ∫ ω, Real.exp (μ * ∑ p : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * wickCosineHeat m δ N β θ ω (gridPt (L + 1) p + shift)) ∂gffMeasure m hm)
      atTop
      (𝓝 (∫ ω, Real.exp (μ * ∫ x in quarterSquare, wickCosineHeat m δ N β θ ω (x + shift)) ∂gffMeasure m hm)) := by
  let S : ℕ → GFFSample → ℝ := fun L ω =>
    ∑ p : Fin (L + 1) × Fin (L + 1), gridWt (L + 1) * wickCosineHeat m δ N β θ ω (gridPt (L + 1) p + shift)
  let B0 : ℝ := Real.exp (|μ| * ((1 / 16) * Real.exp (β ^ 2 / 2 * heatVar m δ N)))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B0) ?_ (integrable_const B0) ?_ ?_
  · intro L
    have hmS : Measurable (S L) := Finset.measurable_sum _ fun p _ => measurable_const.mul
      (measurable_wickCosineHeat_eval m δ N β θ (gridPt (L + 1) p + shift))
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hmS)).aestronglyMeasurable
  · intro L; refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hS_bd : |S L ω| ≤ (1 / 16) * Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt_bd : ∀ p : Fin (L + 1) × Fin (L + 1),
          |gridWt (L + 1) * wickCosineHeat m δ N β θ ω (gridPt (L + 1) p + shift)| ≤
            gridWt (L + 1) * Real.exp (β ^ 2 / 2 * heatVar m δ N) := fun p => by
        rw [abs_mul, abs_of_nonneg (gridWt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (gridWt_nonneg _)
        unfold wickCosineHeat
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      have hsum_wt : (∑ _p : Fin (L + 1) × Fin (L + 1), gridWt (L + 1)) = 1 / 16 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, gridWt]
        have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
        push_cast; field_simp [hne]
      refine (Finset.sum_le_sum fun p _ => hpt_bd p).trans_eq ?_
      rw [← Finset.sum_mul, hsum_wt]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS_bd (abs_nonneg μ))
  · refine Eventually.of_forall fun ω =>
      (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (tendsto_quarterSquare_riemannSum
        ((continuous_wickCosineHeat m δ N β θ ω).comp (continuous_id.add continuous_const))))

/-- Explicit uniform quarter-square exponential moment constant. -/
def sgQuarterBound (β μ M_plus : ℝ) : ℝ :=
  let α : ℝ := β ^ 2 / (4 * Real.pi)
  let C_q : ℝ := |μ| ^ 2 * Real.exp (β ^ 2 * M_plus) * (sgPairIntBound α + 1)
  4 * ∑' n : ℕ, ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C_q ^ n

private lemma sgQuarterBound_pos {β μ M_plus : ℝ} (hβ : β ^ 2 < 4 * Real.pi) :
    0 < sgQuarterBound β μ M_plus := by
  let α : ℝ := β ^ 2 / (4 * Real.pi)
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; exact hβ
  let C_q : ℝ := |μ| ^ 2 * Real.exp (β ^ 2 * M_plus) * (sgPairIntBound α + 1)
  have hC_q_nn : 0 ≤ C_q := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (by linarith [sgPairIntBound_pos hα_lt])
  have hsum_q := summable_sg_stability_series hα_lt hC_q_nn
  have h0 : (1 : ℝ) ≤ ∑' n : ℕ, ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C_q ^ n :=
    calc (1 : ℝ) = (((0 : ℕ).factorial : ℝ) ^ (max (2 * α) 1) / (((0 : ℕ).factorial : ℝ) ^ 2)) * C_q ^ 0 := by simp
      _ ≤ _ := hsum_q.le_tsum 0 fun k _ => by positivity
  unfold sgQuarterBound; dsimp only; linarith

private lemma eventually_grid_sgPairKernel_le {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hα1 : α < 1) :
    ∀ᶠ L : ℕ in atTop,
      ∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * gridWt (L + 1) * sgPairKernel δ α (gridPt (L + 1) a) (gridPt (L + 1) b) ≤
      sgPairIntBound α + 1 := by
  have hJ_lim := tendsto_quarterSquare_sq_riemannSum (continuous_sgPairKernel hδ hα hα1)
  have hlt : ∫ p in quarterSquare ×ˢ quarterSquare, sgPairKernel δ α p.1 p.2 < sgPairIntBound α + 1 :=
    lt_of_le_of_lt (integral_quarterSquare_sgPairKernel_le hδ hα hα1) (by linarith)
  exact (hJ_lim.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le

/-- Uniform exponential moment bound over any translated quarter-square `quarterSquare + shift`. -/
theorem integral_exp_quarterSquare_wickCosineHeat_le {m β μ : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) :
    ∃ M_q : ℝ, 0 < M_q ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ) (θ : ℝ) (shift : ℝ × ℝ),
      ∫ ω, Real.exp (μ * ∫ x in quarterSquare, wickCosineHeat m δ N β θ ω (x + shift))
        ∂gffMeasure m hm ≤ M_q := by
  obtain ⟨M_plus, _, hdiag⟩ := sgDomPlusKernel_diag_le hm
  refine ⟨sgQuarterBound β μ M_plus, sgQuarterBound_pos hβ, fun δ hδ hδ1 N θ shift => ?_⟩
  have hα_nn : 0 ≤ β ^ 2 / (4 * Real.pi) := by positivity
  have hα_lt : β ^ 2 / (4 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; exact hβ
  have hJ_ev := eventually_grid_sgPairKernel_le hδ hα_nn hα_lt
  exact le_of_tendsto (tendsto_integral_exp_grid_wickCosineHeat hm δ N β θ μ shift)
    (hJ_ev.mono fun L hL => quarterSquare_grid_exp_le hm hβ hdiag hδ hδ1 N θ shift L hL)

/-! ### 2. 16-Square Subdivision of `[0, 1]²`, AM-GM, & Headline Stability Theorem -/

/-- Exact 16-term AM-GM inequality: for any `a : Fin 4 × Fin 4 → ℝ` with `a k ≥ 0`,
`∏ k, a k ≤ (1 / 16) * ∑ k, (a k) ^ 16`. -/
theorem prod_fin4_sq_le_avg_pow16 (a : Fin 4 × Fin 4 → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∏ k : Fin 4 × Fin 4, a k ≤ (1 / 16 : ℝ) * ∑ k : Fin 4 × Fin 4, (a k) ^ 16 := by
  have am2 : ∀ x y : ℝ, x * y ≤ (x ^ 2 + y ^ 2) / 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
  have am4 : ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 →
      x0 * x1 * (x2 * x3) ≤ (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) / 4 := fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    have h12 : x0 * x1 ≤ (x0 ^ 2 + x1 ^ 2) / 2 := am2 x0 x1
    have h34 : x2 * x3 ≤ (x2 ^ 2 + x3 ^ 2) / 2 := am2 x2 x3
    have ha' : (x0 * x1) * (x2 * x3) ≤ ((x0 * x1) ^ 2 + (x2 * x3) ^ 2) / 2 := am2 _ _
    have hb1 : (x0 * x1) ^ 2 ≤ ((x0 ^ 2 + x1 ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h0 h1) h12 2
    have hb2 : (x2 * x3) ^ 2 ≤ ((x2 ^ 2 + x3 ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h2 h3) h34 2
    have hc1 : ((x0 ^ 2 + x1 ^ 2) / 2) ^ 2 ≤ (x0 ^ 4 + x1 ^ 4) / 2 := by nlinarith [sq_nonneg (x0 ^ 2 - x1 ^ 2)]
    have hc2 : ((x2 ^ 2 + x3 ^ 2) / 2) ^ 2 ≤ (x2 ^ 4 + x3 ^ 4) / 2 := by nlinarith [sq_nonneg (x2 ^ 2 - x3 ^ 2)]
    linarith
  have hrow : ∀ i : Fin 4, ∏ j : Fin 4, a (i, j) ≤ (1 / 4 : ℝ) * ∑ j : Fin 4, (a (i, j)) ^ 4 := fun i => by
    rw [Fin.prod_univ_four, Fin.sum_univ_four]
    have h := am4 (a (i, 0)) (a (i, 1)) (a (i, 2)) (a (i, 3)) (ha _) (ha _) (ha _) (ha _)
    linarith
  have houter := am4 (∏ j : Fin 4, a (0, j)) (∏ j : Fin 4, a (1, j))
    (∏ j : Fin 4, a (2, j)) (∏ j : Fin 4, a (3, j))
    (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => ha _)
    (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => ha _)
  have hpow4 : ∀ i : Fin 4, (∏ j : Fin 4, a (i, j)) ^ 4 ≤ (1 / 4 : ℝ) * ∑ j : Fin 4, (a (i, j)) ^ 16 := fun i => by
    have h1 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => ha _) (hrow i) 4
    have h2 : ((1 / 4 : ℝ) * ∑ j : Fin 4, (a (i, j)) ^ 4) ^ 4 ≤
        (1 / 4 : ℝ) * ∑ j : Fin 4, ((a (i, j)) ^ 4) ^ 4 := by
      have hconv := (convexOn_pow 4).map_sum_le (t := Finset.univ)
        (w := fun _ : Fin 4 => (1 / 4 : ℝ)) (p := fun j : Fin 4 => (a (i, j)) ^ 4)
        (fun _ _ => by norm_num) (by simp) (fun j _ => Set.mem_Ici.mpr (by positivity))
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      exact hconv
    refine h1.trans (h2.trans_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.prod_prod_type, Fin.prod_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four]
  have h0 := hpow4 0; have h1 := hpow4 1; have h2 := hpow4 2; have h3 := hpow4 3
  linarith

private lemma setIntegral_unitSquare_eq_sum_quarterSquare {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ x in unitSquare, f x =
      ∑ p : Fin 4 × Fin 4, ∫ x in quarterSquare,
        f (x + (((p.1 : ℝ) / 4 + 1 / 8), ((p.2 : ℝ) / 4 + 1 / 8))) := by
  unfold unitSquare
  rw [setIntegral_congr_set (ae_Icc_sq_Ico (0 : ℝ) 1)]
  let sub1D (k : Fin 4) : Set ℝ := Set.Ico ((k : ℝ) / 4) (((k : ℝ) + 1) / 4)
  have hu1 : (⋃ k : Fin 4, sub1D k) = Set.Ico (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_iUnion, sub1D, Set.mem_Ico]
    constructor
    · rintro ⟨k, h1, h2⟩
      have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hk2 : (k : ℝ) + 1 ≤ 4 := by exact_mod_cast k.isLt
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      by_cases hq1 : t < 1 / 4
      · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases hq2 : t < 2 / 4
        · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
        · by_cases hq3 : t < 3 / 4
          · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
          · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩
  have hpart : (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =
      ⋃ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), sub1D p.1 ×ˢ sub1D p.2 := by
    ext ⟨x, y⟩; simp only [Set.mem_prod, ← hu1, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(i, j), hi, hj⟩, fun ⟨⟨i, j⟩, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
  have hdisj1 : ∀ {i j : Fin 4}, i ≠ j → Disjoint (sub1D i) (sub1D j) := fun {i j} hij => by
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    unfold sub1D at hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hi.2, hj.1]
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith [hj.2, hi.1]
  rw [hpart, MeasureTheory.integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun p _ => ?_
    let sh : ℝ × ℝ := ((p.1 : ℝ) / 4 + 1 / 8, (p.2 : ℝ) / 4 + 1 / 8)
    unfold quarterSquare
    rw [setIntegral_congr_set (ae_Icc_sq_Ico (-1 / 8) (1 / 8)),
      ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico),
      ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico),
      ← MeasureTheory.integral_add_right_eq_self ((sub1D p.1 ×ˢ sub1D p.2).indicator f) sh]
    congr 1; ext ⟨x1, x2⟩
    by_cases hx : (x1, x2) ∈ Set.Ico (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Ico (-1 / 8 : ℝ) (1 / 8)
    · have hxs : (x1, x2) + sh ∈ sub1D p.1 ×ˢ sub1D p.2 := by
        simp only [Set.mem_prod, sub1D, Set.mem_Ico, Prod.fst_add, Prod.snd_add, sh] at hx ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx]
    · have hxs : (x1, x2) + sh ∉ sub1D p.1 ×ˢ sub1D p.2 := fun h => hx (by
        simp only [Set.mem_prod, sub1D, Set.mem_Ico, Prod.fst_add, Prod.snd_add, sh] at h ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
  · intro p _; exact measurableSet_Ico.prod measurableSet_Ico
  · intro p _ q _ hpq
    refine Set.disjoint_left.mpr fun x ⟨h1, h2⟩ ⟨h3, h4⟩ => ?_
    by_cases hfst : p.1 = q.1
    · exact Set.disjoint_left.mp (hdisj1 (fun h => hpq (Prod.ext hfst h))) h2 h4
    · exact Set.disjoint_left.mp (hdisj1 hfst) h1 h3
  · intro p _
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      fun x hx => ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩

/-- **Headline Uniform Subcritical Sine-Gordon Exponential Moment Stability Bound:**
for every `m > 0`, every subcritical frequency `β` with `β² < 4π`, and every coupling `μ ∈ ℝ`,
there exists a finite constant `M > 0` such that
`∫ exp(μ · sineGordonHeatCutoff m δ N β θ ω) ∂gffMeasure m hm ≤ M`
uniformly for ALL UV heat cutoffs `δ ∈ (0, 1]`, ALL Fourier truncations `N : ℕ`, and ALL `θ ∈ ℝ`. -/
theorem exists_uniform_exp_moment_bound_sineGordon {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ) (θ : ℝ),
      ∫ ω, Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω) ∂gffMeasure m hm ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := integral_exp_quarterSquare_wickCosineHeat_le (μ := 16 * μ) hm hβ
  refine ⟨M, hM_pos, fun δ hδ hδ1 N θ => ?_⟩
  let sh : Fin 4 × Fin 4 → ℝ × ℝ := fun p => ((p.1 : ℝ) / 4 + 1 / 8, (p.2 : ℝ) / 4 + 1 / 8)
  let V : Fin 4 × Fin 4 → GFFSample → ℝ := fun p ω =>
    ∫ x in quarterSquare, wickCosineHeat m δ N β θ ω (x + sh p)
  have hsplit : ∀ ω, sineGordonHeatCutoff m δ N β θ ω = ∑ p : Fin 4 × Fin 4, V p ω := fun ω =>
    setIntegral_unitSquare_eq_sum_quarterSquare (continuous_wickCosineHeat m δ N β θ ω)
  have hpt_le : ∀ ω, Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω) ≤
      (1 / 16 : ℝ) * ∑ p : Fin 4 × Fin 4, Real.exp ((16 * μ) * V p ω) := fun ω => by
    rw [hsplit ω, Finset.mul_sum, Real.exp_sum]
    refine (prod_fin4_sq_le_avg_pow16 (fun p => Real.exp (μ * V p ω)) (fun _ => (Real.exp_pos _).le)).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hint_V : ∀ p : Fin 4 × Fin 4, Integrable (fun ω => Real.exp ((16 * μ) * V p ω)) (gffMeasure m hm) := fun p => by
    have hmeas : Measurable (V p) := measurable_quarterSquare_wickCosineHeat m δ N β θ (sh p)
    refine (integrable_const (Real.exp (|16 * μ| * ((1 / 16) * Real.exp (β ^ 2 / 2 * heatVar m δ N))))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := norm_integral_le_integral_norm (f := fun x => wickCosineHeat m δ N β θ ω (x + sh p))
      (μ := volume.restrict quarterSquare)
    have h2 : ∫ x in quarterSquare, ‖wickCosineHeat m δ N β θ ω (x + sh p)‖ ≤
        ∫ _x in quarterSquare, Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
      refine setIntegral_mono_on
        (((continuous_wickCosineHeat m δ N β θ ω).comp (continuous_id.add continuous_const)).norm.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc))
        (integrableOn_const (by
          unfold quarterSquare; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
        (measurableSet_Icc.prod measurableSet_Icc) fun x _ => by
          rw [Real.norm_eq_abs]; unfold wickCosineHeat; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    have hv : ∫ _x in quarterSquare, Real.exp (β ^ 2 / 2 * heatVar m δ N) =
        (1 / 16) * Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      have hvQ : volume quarterSquare = ENNReal.ofReal (1 / 16 : ℝ) := by
        unfold quarterSquare; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          show (1 / 8 : ℝ) - (-1 / 8) = 1 / 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num
      rw [hvQ, ENNReal.toReal_ofReal (by norm_num)]
    simpa [Real.norm_eq_abs, V] using h1.trans (h2.trans_eq hv)
  have hint_lhs : Integrable (fun ω => Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω)) (gffMeasure m hm) := by
    have hmeas_sg : Measurable (sineGordonHeatCutoff m δ N β θ) := by
      rw [show sineGordonHeatCutoff m δ N β θ = fun ω => ∑ p : Fin 4 × Fin 4, V p ω from funext hsplit]
      exact Finset.measurable_sum _ fun p _ => measurable_quarterSquare_wickCosineHeat m δ N β θ (sh p)
    exact ((integrable_finsetSum _ fun p _ => hint_V p).const_mul (1 / 16 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_sg)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt_le ω)
  calc ∫ ω, Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω) ∂gffMeasure m hm
      ≤ ∫ ω, (1 / 16 : ℝ) * ∑ p : Fin 4 × Fin 4, Real.exp ((16 * μ) * V p ω) ∂gffMeasure m hm :=
        integral_mono hint_lhs ((integrable_finsetSum _ fun p _ => hint_V p).const_mul _) hpt_le
    _ = (1 / 16 : ℝ) * ∑ p : Fin 4 × Fin 4, ∫ ω, Real.exp ((16 * μ) * V p ω) ∂gffMeasure m hm := by
        rw [integral_const_mul, integral_finsetSum _ fun p _ => hint_V p]
    _ ≤ (1 / 16 : ℝ) * ∑ _p : Fin 4 × Fin 4, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hM δ hδ hδ1 N θ (sh p)) (by norm_num)
    _ = M := by simp

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
