/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsSetup
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterConnected

/-!
# One-Sided Exponential Taylor Bounds, Marginal Identity, and Uniform `L⁴` Moment Bounds

Establishes the one-sided (`0 ≤ lam ≤ 1 / 2`) moment and Taylor estimates used for both the
single-square (`Γ = ∅`) and one-step (`|Γ| = 1`) weak-coupling expansions:

1. **Elementary one-sided exponential bounds (`abs_exp_neg_sub_one_le`,
   `abs_exp_neg_sub_one_add_le`):**
   `|exp (-y) - 1| ≤ |y| * (1 + exp (-y))` and `|exp (-y) - (1 - y)| ≤ y ^ 2 * (1 + exp (-y))`
   for all `y : ℝ`.
2. **Marginal identity (`integral_subCov_eq_of_dependsOnlyOn`):**
   for `S ⊆ Λ₀`, any `IsSmoothPoly G` with `DependsOnlyOn M Λ₀ S G` has the same expectation
   under `subCov M m Λ₀ S` and `subCov M m Λ₀ Λ₀`.
3. **Uniform `(M, Λ₀)` `L⁴` moment bounds (`sqActionHD_L4_le`, `one_add_blockBulkW_L4_le`,
   `smearedProd_L4_le`):**
   bounds `∫ (sqActionHD Δ)^4`, `∫ (1 + blockBulkW S)^4` (`0 ≤ lam ≤ 1 / 2`), and
   `∫ (smearedProd fs)^4` uniformly in `(M, Λ₀, m ≥ 8)` via `wick_graph_sum_L2_le` and
   `bkar_exp_action_le_stab_pow`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Elementary One-Sided Exponential Inequalities and Hölder Helpers -/

theorem abs_exp_neg_sub_one_le (y : ℝ) :
    |Real.exp (-y) - 1| ≤ |y| * (1 + Real.exp (-y)) := by
  by_cases hy : 0 ≤ y
  · have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hy]
    nlinarith [Real.exp_pos (-y)]
  · push Not at hy
    have h1 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    have h2 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have h3 : Real.exp (-y) * (1 + y) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-y)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    rw [abs_of_nonneg (by linarith), abs_of_neg hy]
    nlinarith [Real.exp_pos (-y)]

theorem abs_exp_neg_sub_one_add_le (y : ℝ) :
    |Real.exp (-y) - (1 - y)| ≤ y ^ 2 * (1 + Real.exp (-y)) := by
  have hge : 0 ≤ Real.exp (-y) - (1 - y) := by linarith [Real.add_one_le_exp (-y)]
  rw [abs_of_nonneg hge]
  set u : ℝ := -y
  have huy : y ^ 2 = u ^ 2 := by dsimp only [u]; ring
  rw [show 1 - y = 1 + u by dsimp only [u]; ring, huy]
  by_cases hu : u ≤ 0
  · let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
    have hg_anti : AntitoneOn g (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) ?_ ?_ ?_
      · exact (by fun_prop : Continuous g).continuousOn
      · exact (by fun_prop : Differentiable ℝ g).differentiableOn
      · intro t _
        have hd : HasDerivAt g (1 + t - Real.exp t) t := by
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using ((hasDerivAt_pow 2 t).div_const 2)
          exact (h1.add h2).sub (Real.hasDerivAt_exp t)
        rw [hd.deriv]; linarith [Real.add_one_le_exp t]
    have h0 : g 0 ≤ g u := hg_anti hu (Set.mem_Iic.mpr le_rfl) hu
    dsimp only [g] at h0; simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Real.exp_zero, sub_self] at h0
    nlinarith [Real.exp_pos u, sq_nonneg u]
  · push Not at hu
    let h' : ℝ → ℝ := fun t => 1 + (t ^ 2 + 2 * t - 1) * Real.exp t
    let h : ℝ → ℝ := fun t => 1 + t + (t ^ 2 - 1) * Real.exp t
    have hh'_mono : MonotoneOn h' (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous h').continuousOn
        (by fun_prop : Differentiable ℝ h').differentiableOn fun t ht => ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt h' ((t ^ 2 + 4 * t + 1) * Real.exp t) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 + 2 * x - 1) (2 * t + 2) t := by
          have h1 := hasDerivAt_pow 2 t
          have h2 := (hasDerivAt_id t).const_mul (2 : ℝ)
          simpa [pow_one, mul_one] using (h1.add h2).sub_const 1
        have hm := hp.mul (Real.hasDerivAt_exp t)
        have ha := hm.const_add (1 : ℝ)
        exact ha.congr_deriv (by ring)
      rw [hd.deriv]
      have ht0 : 0 ≤ t := Set.mem_Ioi.mp ht |>.le
      exact mul_nonneg (by nlinarith) (Real.exp_pos t).le
    have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous h).continuousOn
        (by fun_prop : Differentiable ℝ h).differentiableOn fun t ht => ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt h (h' t) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * t) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).sub_const 1
        have hm := hp.mul (Real.hasDerivAt_exp t)
        have ha := ((hasDerivAt_id t).const_add (1 : ℝ)).add hm
        exact ha.congr_deriv (by dsimp only [h']; ring)
      rw [hd.deriv]
      have h0 : h' 0 ≤ h' t := hh'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
      dsimp only [h'] at h0; norm_num at h0; linarith
    have h0 : h 0 ≤ h u := hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu.le
    dsimp only [h] at h0; norm_num at h0
    nlinarith [sq_nonneg u]

/-- Elementary `L⁴` Hölder / double Cauchy–Schwarz bound for `∫ |A| * |B| * |C|` when `A ∈ L⁴`,
`B ∈ L⁴`, and `C ∈ L²`. -/
theorem abs_integral_triple_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B C : α → ℝ}
    (hA4 : Integrable (fun φ => (A φ) ^ 4) μ)
    (hB4 : Integrable (fun φ => (B φ) ^ 4) μ)
    (hC2 : Integrable (fun φ => (C φ) ^ 2) μ)
    (hAB2 : Integrable (fun φ => (A φ * B φ) ^ 2) μ)
    (hABC : Integrable (fun φ => A φ * B φ * C φ) μ)
    {M_A M_B M_C : ℝ} (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C)
    (h1 : ∫ φ, (A φ) ^ 4 ∂μ ≤ M_A ^ 4) (h2 : ∫ φ, (B φ) ^ 4 ∂μ ≤ M_B ^ 4)
    (h3 : ∫ φ, (C φ) ^ 2 ∂μ ≤ M_C ^ 2) :
    |∫ φ, A φ * B φ * C φ ∂μ| ≤ M_A * M_B * M_C := by
  have hA2B2 : Integrable (fun φ => (A φ) ^ 2 * (B φ) ^ 2) μ :=
    hAB2.congr (Eventually.of_forall fun φ => by ring)
  have hAB2_le : ∫ φ, (A φ * B φ) ^ 2 ∂μ ≤ (M_A * M_B) ^ 2 := by
    have hsq : ∫ φ, (A φ * B φ) ^ 2 ∂μ = ∫ φ, (A φ) ^ 2 * (B φ) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hsq]
    have h1' : ∫ φ, ((A φ) ^ 2) ^ 2 ∂μ ≤ (M_A ^ 2) ^ 2 := by
      have heq : (fun φ => ((A φ) ^ 2) ^ 2) = fun φ => (A φ) ^ 4 := funext fun _ => by ring
      rw [heq]; linarith [show (M_A ^ 2) ^ 2 = M_A ^ 4 by ring]
    have h2' : ∫ φ, ((B φ) ^ 2) ^ 2 ∂μ ≤ (M_B ^ 2) ^ 2 := by
      have heq : (fun φ => ((B φ) ^ 2) ^ 2) = fun φ => (B φ) ^ 4 := funext fun _ => by ring
      rw [heq]; linarith [show (M_B ^ 2) ^ 2 = M_B ^ 4 by ring]
    have hcs := abs_integral_mul_le_of_sq_le
      (hA4.congr (Eventually.of_forall fun _ => by ring))
      (hB4.congr (Eventually.of_forall fun _ => by ring))
      hA2B2 (sq_nonneg M_A) (sq_nonneg M_B) h1' h2'
    exact (le_abs_self _).trans (hcs.trans_eq (by ring))
  exact abs_integral_mul_le_of_sq_le hAB2 hC2 hABC (mul_nonneg hMA hMB) hMC hAB2_le h3

/-! ### 2. Marginal Identity Between `subCov S` and `subCov Λ₀` -/

theorem integral_subCov_eq_of_dependsOnlyOn {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ S : Finset (ℤ × ℤ)) {G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    (hG_sp : IsSmoothPoly G) (hG_dep : DependsOnlyOn M Λ₀ S G) :
    ∫ φ, G φ ∂gaussianMeasureOfCov (subCov M m Λ₀ S) (subCov_psd_and_le_blockNeu hM hm Λ₀ S).1 =
      ∫ φ, G φ ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1 := by
  let Ω := unionUnitSquares M Λ₀
  let projS : (↥Ω → ℝ) → (↥Ω → ℝ) := fun φ x => if sqOf M x.1 ∈ S then φ x else 0
  have hπ_meas : Measurable projS :=
    measurable_pi_lambda _ fun x => by
      by_cases hx : sqOf M x.1 ∈ S
      · simp only [projS, hx, ↓reduceIte]; exact measurable_pi_apply x
      · simp only [projS, hx, ↓reduceIte]; exact measurable_const
  have hG_π : ∀ φ, G (projS φ) = G φ := fun φ => hG_dep (projS φ) φ fun x hx => if_pos hx
  let μS := gaussianMeasureOfCov (subCov M m Λ₀ S) (subCov_psd_and_le_blockNeu hM hm Λ₀ S).1
  let μL := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
  have hlaw : μS.map projS = μL.map projS := by
    have : IsProbabilityMeasure (μS.map projS) := Measure.isProbabilityMeasure_map hπ_meas.aemeasurable
    have : IsProbabilityMeasure (μL.map projS) := Measure.isProbabilityMeasure_map hπ_meas.aemeasurable
    refine measure_pi_ext_of_exp_I fun a => ?_
    have hcont : Continuous (fun φ : ↥Ω → ℝ => Complex.exp (↑(∑ i : ↥Ω, a i * φ i) * Complex.I)) := by
      fun_prop
    rw [integral_map hπ_meas.aemeasurable hcont.aestronglyMeasurable,
      integral_map hπ_meas.aemeasurable hcont.aestronglyMeasurable]
    let aS : ↥Ω → ℝ := fun x => if sqOf M x.1 ∈ S then a x else 0
    have hsum : ∀ φ : ↥Ω → ℝ, (∑ x : ↥Ω, a x * projS φ x) = ∑ x : ↥Ω, aS x * φ x := fun φ =>
      Finset.sum_congr rfl fun x _ => by dsimp only [projS, aS]; split_ifs <;> ring
    simp_rw [hsum]
    rw [gaussianMeasureOfCov_integral_exp_I, gaussianMeasureOfCov_integral_exp_I]
    have hquad : aS ⬝ᵥ (subCov M m Λ₀ S *ᵥ aS) = aS ⬝ᵥ (subCov M m Λ₀ Λ₀ *ᵥ aS) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 ∈ S
      · simp only [aS, hx, ↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : sqOf M y.1 ∈ S
        · simp only [hy, ↓reduceIte]; congr 1
          rw [subCov_full hM m Λ₀]
          unfold subCov chainCov bkarCovMat latticeDirichletGreenMat
          simp only [Matrix.of_apply]
          have hc := chainCoupling_mem (blocks := fun _ : Fin 1 => S)
            (fun i j hne => (hne (Fin.ext (by omega))).elim) (fun i : Fin 0 => Fin.elim0 i)
            (le_refl (0 : Fin 1)) hx hy
          have hempty : Finset.univ.filter (fun j : Fin 0 => (0 : Fin 1).1 ≤ j.1 ∧ j.1 < (0 : Fin 1).1) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun j _ => Fin.elim0 j
          rw [hc, hempty, Finset.prod_empty, one_mul]
        · simp only [hy, ↓reduceIte, mul_zero]
      · simp only [aS, hx, ↓reduceIte, zero_mul]
    rw [hquad]
  have hcontG : Continuous G := (hG_sp.contDiff 0).continuous
  calc ∫ φ, G φ ∂μS = ∫ φ, G (projS φ) ∂μS := integral_congr_ae (Eventually.of_forall fun φ => (hG_π φ).symm)
    _ = ∫ φ, G φ ∂(μS.map projS) := (integral_map hπ_meas.aemeasurable hcontG.aestronglyMeasurable).symm
    _ = ∫ φ, G φ ∂(μL.map projS) := by rw [hlaw]
    _ = ∫ φ, G (projS φ) ∂μL := integral_map hπ_meas.aemeasurable hcontG.aestronglyMeasurable
    _ = ∫ φ, G φ ∂μL := integral_congr_ae (Eventually.of_forall hG_π)

/-! ### 3. Uniform `(M, Λ₀)` `L⁴` Moment Bounds (`sqActionHD`, `1 + blockBulkW`, `smearedProd`) -/

/-- Explicit `(M, Λ₀, m)`-free `L⁴` constant for `sqActionHD M m Λ₀ Δ`. -/
def sqActionL4Const : ℝ :=
  3 * (8 ^ 8 * bulkWickLegBound ^ 8 +
    36 * bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4 +
    9 * bulkShiftL4Bound ^ 2)

theorem sqActionL4Const_pos : 0 < sqActionL4Const := by
  unfold sqActionL4Const
  have h1 := one_le_bulkWickLegBound
  have h2 := one_le_bulkShiftL4Bound
  positivity

private theorem pow_four_add3_le (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b - c) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (c - a) ^ 2 := sq_nonneg _
  have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by nlinarith
  have h4 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    have k1 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
    have k2 : 0 ≤ (b ^ 2 - c ^ 2) ^ 2 := sq_nonneg _
    have k3 : 0 ≤ (c ^ 2 - a ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by linarith
    _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring

private theorem wickPoly_four_shift' (v h t : ℝ) :
    wickPoly 4 (v + h) t = wickPoly 4 v t - 6 * h * wickPoly 2 v t + 3 * h ^ 2 := by
  simp only [wickPoly]; ring

/-- Uniform `(M, Λ₀, m ≥ 8, C)` fourth-moment bound on `sqActionHD M m Λ₀ Δ`. -/
theorem sqActionHD_L4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) :
    ∫ φ, (sqActionHD M m Λ₀ Δ φ) ^ 4 ∂gaussianMeasureOfCov C hC ≤ sqActionL4Const ^ 4 := by
  have hm1 : 1 ≤ m := by linarith
  let Ω := unionUnitSquares M Λ₀
  let h : ↥Ω → ℝ := fun x => latticeWickShift (M : ℝ)⁻¹ m Ω x.1
  let W4 : (↥Ω → ℝ) → ℝ := fun φ =>
    ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, if sqOf M x.1 = Δ then wickPoly 4 (C x x) (φ x) else 0
  let W2 : (↥Ω → ℝ) → ℝ := fun φ =>
    ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, if sqOf M x.1 = Δ then h x * wickPoly 2 (C x x) (φ x) else 0
  let W0 : ℝ := ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, if sqOf M x.1 = Δ then (h x) ^ 2 else 0
  have hsplit : ∀ φ, sqActionHD M m Λ₀ Δ φ = W4 φ + (-6 * W2 φ) + 3 * W0 := fun φ => by
    unfold sqActionHD; dsimp only [W4, W2, W0]
    rw [show ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, (if sqOf M x.1 = Δ then wickPoly 4 (C x x) (φ x) else 0) +
        -6 * (((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, (if sqOf M x.1 = Δ then h x * wickPoly 2 (C x x) (φ x) else 0)) +
        3 * (((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, (if sqOf M x.1 = Δ then (h x) ^ 2 else 0)) =
        ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω,
          ((if sqOf M x.1 = Δ then wickPoly 4 (C x x) (φ x) else 0) +
           (-6) * (if sqOf M x.1 = Δ then h x * wickPoly 2 (C x x) (φ x) else 0) +
           3 * (if sqOf M x.1 = Δ then (h x) ^ 2 else 0)) by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : sqOf M x.1 = Δ
    · simp only [hx, ↓reduceIte]
      have hsh : freeLatticeGreen (M : ℝ)⁻¹ m 0 = C x x + h x := by
        rw [hC_diag x]; dsimp only [h]; unfold latticeWickShift; ring
      rw [hsh, wickPoly_four_shift']; ring
    · simp only [hx, ↓reduceIte]; ring
  have hsqrt_le : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound := by
    calc Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)
        ≤ Real.sqrt (50 * freeGreenSqL4Const) := Real.sqrt_le_sqrt
          (div_le_self (by positivity [freeGreenSqL4Const_pos.le]) (Real.one_le_sqrt.mpr hm1))
      _ ≤ bulkWickLegBound := le_max_right _ _
  -- Bound `∫ W4^4` via `wick_graph_sum_L2_le`
  have hW4_le : ∫ φ, (W4 φ) ^ 4 ∂gaussianMeasureOfCov C hC ≤ (8 ^ 8 * bulkWickLegBound ^ 8) ^ 2 := by
    let vert4 : Fin 8 → Fin 2 := fun a => if a.1 < 4 then 0 else 1
    have hld4 : ∀ v : Fin 2, legDeg vert4 v = 4 := fun v => by fin_cases v <;> decide
    have hX4 : ∀ φ, (W4 φ) ^ 2 = ∑ x : Fin 2 → ↥Ω,
        if ∀ v : Fin 2, sqOf M (x v).1 = Δ then
          (∏ _v : Fin 2, ((M : ℝ)⁻¹) ^ 2 * (1 : ℝ)) * (∏ _e : Fin 0, (0 : ℝ)) *
          (∏ v : Fin 2, wickPoly (legDeg vert4 v) (C (x v) (x v)) (φ (x v)))
        else 0 := fun φ => by
      dsimp only [W4]
      rw [sq, ← Finset.sum_filter]
      have hbij : (∑ p ∈ (Finset.univ.filter fun x : ↥Ω => sqOf M x.1 = Δ) ×ˢ
            (Finset.univ.filter fun x : ↥Ω => sqOf M x.1 = Δ),
            wickPoly 4 (C p.1 p.1) (φ p.1) * wickPoly 4 (C p.2 p.2) (φ p.2)) =
          ∑ x : Fin 2 → ↥Ω, if ∀ v : Fin 2, sqOf M (x v).1 = Δ then
            wickPoly 4 (C (x 0) (x 0)) (φ (x 0)) * wickPoly 4 (C (x 1) (x 1)) (φ (x 1)) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => ![p.1, p.2])
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by
            fin_cases v
            · exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            · exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩)
          (fun p₁ _ p₂ _ heq => Prod.ext (congrFun heq 0) (congrFun heq 1))
          (fun x hx => ⟨(x 0, x 1), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 0⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 1⟩⟩,
            by funext v; fin_cases v <;> rfl⟩)
          (fun _ _ => rfl)
      rw [show ((M : ℝ)⁻¹) ^ 2 * (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), wickPoly 4 (C x x) (φ x)) *
          (((M : ℝ)⁻¹) ^ 2 * (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), wickPoly 4 (C x x) (φ x))) =
          (((M : ℝ)⁻¹) ^ 2 * ((M : ℝ)⁻¹) ^ 2) *
            ((∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), wickPoly 4 (C x x) (φ x)) *
             (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), wickPoly 4 (C x x) (φ x))) by ring,
        Finset.sum_mul_sum, ← Finset.sum_product', hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp only [Fin.prod_univ_two, hld4, Fin.prod_univ_zero, mul_one]
      · ring
    have hbd := wick_graph_sum_L2_le hM hm8 hmδ Λ₀ C hC hC_entry
      (nV := 2) (nE := 0) (nLegs := 8) (fun _ => Δ) (fun _ => hΔ)
      Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun e => Fin.elim0 e)
      (fun _ => false) (fun _ _ => 1) (fun _ _ _ => rfl) vert4
      (fun v => by rw [hld4 v]; simp)
    have heq4 : (fun φ => (W4 φ) ^ 4) = fun φ => ((W4 φ) ^ 2) ^ 2 := funext fun _ => by ring
    rw [heq4]; simp_rw [hX4]
    refine hbd.trans ?_
    have hleg_eq : (∏ _a : Fin 8, ((Finset.univ.filter fun _a' : Fin 8 => True).card : ℝ)) = 8 ^ 8 := by simp
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.prod_empty, Fin.prod_univ_zero, one_mul]
    rw [hleg_eq]
    have hsq_le : 8 ^ 8 * (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ 8 ≤
        8 ^ 8 * bulkWickLegBound ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 8) (by norm_num)
    exact pow_le_pow_left₀ (by positivity) hsq_le 2
  -- Bound `∫ W2^4` via `wick_graph_sum_L2_le`
  have hW2_le : ∫ φ, (W2 φ) ^ 4 ∂gaussianMeasureOfCov C hC ≤
      (bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4) ^ 2 := by
    let vert2 : Fin 4 → Fin 2 := fun a => if a.1 < 2 then 0 else 1
    have hld2 : ∀ v : Fin 2, legDeg vert2 v = 2 := fun v => by fin_cases v <;> decide
    have hX2 : ∀ φ, (W2 φ) ^ 2 = ∑ x : Fin 2 → ↥Ω,
        if ∀ v : Fin 2, sqOf M (x v).1 = Δ then
          (∏ v : Fin 2, ((M : ℝ)⁻¹) ^ 2 * h (x v)) * (∏ _e : Fin 0, (0 : ℝ)) *
          (∏ v : Fin 2, wickPoly (legDeg vert2 v) (C (x v) (x v)) (φ (x v)))
        else 0 := fun φ => by
      dsimp only [W2]
      rw [sq, ← Finset.sum_filter]
      have hbij : (∑ p ∈ (Finset.univ.filter fun x : ↥Ω => sqOf M x.1 = Δ) ×ˢ
            (Finset.univ.filter fun x : ↥Ω => sqOf M x.1 = Δ),
            (h p.1 * wickPoly 2 (C p.1 p.1) (φ p.1)) * (h p.2 * wickPoly 2 (C p.2 p.2) (φ p.2))) =
          ∑ x : Fin 2 → ↥Ω, if ∀ v : Fin 2, sqOf M (x v).1 = Δ then
            (h (x 0) * wickPoly 2 (C (x 0) (x 0)) (φ (x 0))) *
            (h (x 1) * wickPoly 2 (C (x 1) (x 1)) (φ (x 1))) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => ![p.1, p.2])
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by
            fin_cases v
            · exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            · exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩)
          (fun p₁ _ p₂ _ heq => Prod.ext (congrFun heq 0) (congrFun heq 1))
          (fun x hx => ⟨(x 0, x 1), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 0⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 1⟩⟩,
            by funext v; fin_cases v <;> rfl⟩)
          (fun _ _ => rfl)
      rw [show ((M : ℝ)⁻¹) ^ 2 * (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), h x * wickPoly 2 (C x x) (φ x)) *
          (((M : ℝ)⁻¹) ^ 2 * (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), h x * wickPoly 2 (C x x) (φ x))) =
          (((M : ℝ)⁻¹) ^ 2 * ((M : ℝ)⁻¹) ^ 2) *
            ((∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), h x * wickPoly 2 (C x x) (φ x)) *
             (∑ x ∈ Finset.univ.filter (fun x : ↥Ω => sqOf M x.1 = Δ), h x * wickPoly 2 (C x x) (φ x))) by ring,
        Finset.sum_mul_sum, ← Finset.sum_product', hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp only [Fin.prod_univ_two, hld2, Fin.prod_univ_zero, mul_one]; ring
      · ring
    have hbd := wick_graph_sum_L2_le hM hm8 hmδ Λ₀ C hC hC_entry
      (nV := 2) (nE := 0) (nLegs := 4) (fun _ => Δ) (fun _ => hΔ)
      Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun e => Fin.elim0 e)
      (fun _ => true) (fun _ => h) (fun _ hf => by cases hf) vert2
      (fun v => by rw [hld2 v]; simp)
    have heq4 : (fun φ => (W2 φ) ^ 4) = fun φ => ((W2 φ) ^ 2) ^ 2 := funext fun _ => by ring
    rw [heq4]; simp_rw [hX2]
    refine hbd.trans ?_
    have hleg_eq : (∏ _a : Fin 4, ((Finset.univ.filter fun _a' : Fin 4 => Δ = Δ).card : ℝ)) = 4 ^ 4 := by simp
    have hflt : (Finset.univ.filter fun _v : Fin 2 => true = true) = Finset.univ := Finset.filter_true_of_mem fun _ _ => rfl
    rw [hflt, Fin.prod_univ_zero, mul_one, hleg_eq, Fin.prod_univ_two]
    have hloc := sqLocL4_wickShift_le hM hm1 hmδ hΔ
    have hloc_sq : sqLocL4 M Λ₀ Δ h * sqLocL4 M Λ₀ Δ h ≤ bulkShiftL4Bound ^ 2 := by
      rw [sq]; exact mul_le_mul hloc hloc (sqLocL4_nonneg ..) (le_trans zero_le_one one_le_bulkShiftL4Bound)
    have hsq_le : sqLocL4 M Λ₀ Δ h * sqLocL4 M Λ₀ Δ h * 4 ^ 4 *
        (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ 4 ≤
        bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hloc_sq (by norm_num))
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 4) (by positivity)
        (by positivity [one_le_bulkShiftL4Bound])
    exact pow_le_pow_left₀ (by positivity [sqLocL4_nonneg M Λ₀ Δ h]) hsq_le 2
  -- Bound deterministic `W0`
  have hW0_le : |W0| ≤ bulkShiftL4Bound ^ 2 := by
    have hW0_nn : 0 ≤ W0 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
    rw [abs_of_nonneg hW0_nn]
    have hsqU : W0 = ∫ x, (h x) ^ 2 ∂sqUnifMeasure M Λ₀ Δ := by
      rw [integral_sqUnifMeasure M Λ₀ Δ (fun x => (h x) ^ 2)]
    have : IsProbabilityMeasure (sqUnifMeasure M Λ₀ Δ) := isProbabilityMeasure_sqUnifMeasure hM hΔ
    rw [hsqU]
    have hcs := abs_integral_mul_le_of_sq_le (A := fun x => (h x) ^ 2) (X := fun _ => (1 : ℝ))
      (Integrable.of_finite) (integrable_const _) (Integrable.of_finite)
      (by positivity : 0 ≤ (sqLocL4 M Λ₀ Δ h) ^ 2) zero_le_one
      (by
        have h4 : ∫ x, ((h x) ^ 2) ^ 2 ∂sqUnifMeasure M Λ₀ Δ = ∫ x, |h x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ :=
          integral_congr_ae (Eventually.of_forall fun x => by
            have : |h x| ^ 4 = ((h x) ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
            exact this.symm)
        rw [h4]; unfold sqLocL4
        have hnn : 0 ≤ ∫ x, |h x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ :=
          integral_nonneg fun x => pow_nonneg (abs_nonneg (h x)) 4
        rw [← pow_mul, show 2 * 2 = 4 by rfl, ← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num)
      (by simp)
    have h1 : ∫ x, (h x) ^ 2 ∂sqUnifMeasure M Λ₀ Δ ≤ (sqLocL4 M Λ₀ Δ h) ^ 2 := by
      simpa only [mul_one] using (le_abs_self _).trans hcs
    exact h1.trans (pow_le_pow_left₀ (sqLocL4_nonneg ..) (sqLocL4_wickShift_le hM hm1 hmδ hΔ) 2)
  -- Combine via `pow_four_add3_le`
  have hsp4 : IsSmoothPoly W4 :=
    (IsSmoothPoly.finsetSum Finset.univ fun x _ => by
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]; exact isSmoothPoly_wickPoly_eval 4 (C x x) x
      · simp_rw [if_neg hx]; exact isSmoothPoly_const 0).const_mul _
  have hsp2 : IsSmoothPoly W2 :=
    (IsSmoothPoly.finsetSum Finset.univ fun x _ => by
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]; exact (isSmoothPoly_wickPoly_eval 2 (C x x) x).const_mul _
      · simp_rw [if_neg hx]; exact isSmoothPoly_const 0).const_mul _
  have hintV4 := HasPolyBound.integrable (((isSmoothPoly_sqActionHD M m Λ₀ Δ).pow 4).contDiff 0).continuous
    ((isSmoothPoly_sqActionHD M m Λ₀ Δ).pow 4).hasPolyBound C hC
  have hint4 := HasPolyBound.integrable ((hsp4.pow 4).contDiff 0).continuous (hsp4.pow 4).hasPolyBound C hC
  have hint2 := HasPolyBound.integrable ((hsp2.pow 4).contDiff 0).continuous (hsp2.pow 4).hasPolyBound C hC
  have hint2c : Integrable (fun φ => (-6 * W2 φ) ^ 4) (gaussianMeasureOfCov C hC) :=
    (hint2.const_mul 1296).congr (Eventually.of_forall fun _ => by ring)
  have hpt : ∀ φ, (sqActionHD M m Λ₀ Δ φ) ^ 4 ≤ 27 * ((W4 φ) ^ 4 + (-6 * W2 φ) ^ 4 + (3 * W0) ^ 4) := fun φ => by
    rw [hsplit φ]; exact pow_four_add3_le _ _ _
  have hdom : Integrable (fun φ => 27 * ((W4 φ) ^ 4 + (-6 * W2 φ) ^ 4 + (3 * W0) ^ 4)) (gaussianMeasureOfCov C hC) :=
    ((hint4.add hint2c).add (integrable_const _)).const_mul 27
  calc ∫ φ, (sqActionHD M m Λ₀ Δ φ) ^ 4 ∂gaussianMeasureOfCov C hC
      ≤ ∫ φ, 27 * ((W4 φ) ^ 4 + (-6 * W2 φ) ^ 4 + (3 * W0) ^ 4) ∂gaussianMeasureOfCov C hC :=
        integral_mono hintV4 hdom hpt
    _ = 27 * ((∫ φ, (W4 φ) ^ 4 ∂gaussianMeasureOfCov C hC) +
          1296 * (∫ φ, (W2 φ) ^ 4 ∂gaussianMeasureOfCov C hC) + 81 * W0 ^ 4) := by
        rw [integral_const_mul,
          integral_add (f := fun φ => W4 φ ^ 4 + (-6 * W2 φ) ^ 4) (hint4.add hint2c) (integrable_const _),
          integral_add hint4 hint2c, integral_const, probReal_univ, one_smul]
        have hrew : (∫ φ, (-6 * W2 φ) ^ 4 ∂gaussianMeasureOfCov C hC) =
            1296 * ∫ φ, (W2 φ) ^ 4 ∂gaussianMeasureOfCov C hC := by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
        rw [hrew]; ring
    _ ≤ 27 * ((8 ^ 8 * bulkWickLegBound ^ 8) ^ 2 +
          1296 * (bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4) ^ 2 +
          81 * (bulkShiftL4Bound ^ 2) ^ 4) := by
        have hW0_4 : W0 ^ 4 ≤ (bulkShiftL4Bound ^ 2) ^ 4 := by
          have habs4 : |W0| ^ 4 = W0 ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          rw [← habs4]; exact pow_le_pow_left₀ (abs_nonneg _) hW0_le 4
        nlinarith
    _ ≤ sqActionL4Const ^ 4 := by
        set A : ℝ := 8 ^ 8 * bulkWickLegBound ^ 8
        set B : ℝ := 36 * bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4
        set D : ℝ := 9 * bulkShiftL4Bound ^ 2
        have hA1 : 1 ≤ A := by dsimp only [A]; have := one_le_bulkWickLegBound; nlinarith [pow_le_pow_left₀ zero_le_one this 8]
        have hB1 : 1 ≤ B := by
          dsimp only [B]; have h1 := one_le_bulkWickLegBound; have h2 := one_le_bulkShiftL4Bound
          have : 1 ≤ bulkShiftL4Bound ^ 2 := one_le_pow₀ h2
          have : 1 ≤ bulkWickLegBound ^ 4 := one_le_pow₀ h1
          nlinarith
        have hD1 : 1 ≤ D := by dsimp only [D]; have := one_le_pow₀ (n := 2) one_le_bulkShiftL4Bound; linarith
        have hA24 : A ^ 2 ≤ A ^ 4 := by
          have : 1 ≤ A ^ 2 := one_le_pow₀ hA1
          nlinarith [sq_nonneg A]
        have hB24 : B ^ 2 ≤ B ^ 4 := by
          have : 1 ≤ B ^ 2 := one_le_pow₀ hB1
          nlinarith [sq_nonneg B]
        have hD4 : 81 * (bulkShiftL4Bound ^ 2) ^ 4 ≤ D ^ 4 := by dsimp only [D]; nlinarith [pow_nonneg (sq_nonneg bulkShiftL4Bound) 4]
        have hB2eq : 1296 * (bulkShiftL4Bound ^ 2 * 4 ^ 4 * bulkWickLegBound ^ 4) ^ 2 = B ^ 2 := by dsimp only [B]; ring
        have hsq : sqActionL4Const = 3 * (A + B + D) := rfl
        rw [hsq, hB2eq]
        have hpos3 : 81 * (A ^ 4 + B ^ 4 + D ^ 4) ≤ (3 * (A + B + D)) ^ 4 := by
          have hA0 : 0 ≤ A := by linarith
          have hB0 : 0 ≤ B := by linarith
          have hD0 : 0 ≤ D := by linarith
          have h4_le : A ^ 4 + B ^ 4 + D ^ 4 ≤ (A + B + D) ^ 4 := by
            have hstep : (A + B + D) ^ 4 - (A ^ 4 + B ^ 4 + D ^ 4) =
                4 * A ^ 3 * (B + D) + 4 * B ^ 3 * (A + D) + 4 * D ^ 3 * (A + B) +
                6 * (A ^ 2 * B ^ 2 + B ^ 2 * D ^ 2 + D ^ 2 * A ^ 2) +
                12 * A * B * D * (A + B + D) := by ring
            have hnn : 0 ≤ 4 * A ^ 3 * (B + D) + 4 * B ^ 3 * (A + D) + 4 * D ^ 3 * (A + B) +
                6 * (A ^ 2 * B ^ 2 + B ^ 2 * D ^ 2 + D ^ 2 * A ^ 2) +
                12 * A * B * D * (A + B + D) := by positivity
            linarith
          have h34 : (3 * (A + B + D)) ^ 4 = 81 * (A + B + D) ^ 4 := by ring
          linarith
        nlinarith

/-- Uniform `(M, Λ₀)` fourth-moment bound on `1 + blockBulkW S` for `0 ≤ lam ≤ 1 / 2`. -/
theorem one_add_blockBulkW_L4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {S : Finset (ℤ × ℤ)} (hS : S ⊆ Λ₀)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) :
    ∫ φ, (1 + blockBulkW M m Λ₀ lam S φ) ^ 4 ∂gaussianMeasureOfCov C hC ≤
      8 * (1 + sqNeuStabConst ^ S.card) := by
  have h4eq : (fun φ => (blockBulkW M m Λ₀ lam S φ) ^ 4) =
      fun φ => Real.exp (-(4 * lam) * ∑ Δ ∈ S, sqActionHD M m Λ₀ Δ φ) := funext fun φ => by
    unfold blockBulkW bulkW
    rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Finset.mul_sum]; congr 1; push_cast; ring
  have hstab := bkar_exp_action_le_stab_pow hM hm1 hmδ Λ₀ hS (by linarith : (0 : ℝ) ≤ 4 * lam)
    (by linarith : 4 * lam ≤ 2) hC hC_le hC_diag
  have hsp : IsSmoothPoly (fun φ => (1 + blockBulkW M m Λ₀ lam S φ) ^ 4) :=
    ((isSmoothPoly_const 1).add (isSmoothPoly_blockBulkW M m Λ₀ hlam0 S)).pow 4
  have hintL := HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
  have hint4 : Integrable (fun φ => (blockBulkW M m Λ₀ lam S φ) ^ 4) (gaussianMeasureOfCov C hC) := by
    rw [h4eq]; exact hstab.1
  have hpt : ∀ φ, (1 + blockBulkW M m Λ₀ lam S φ) ^ 4 ≤ 8 * (1 + (blockBulkW M m Λ₀ lam S φ) ^ 4) := fun φ => by
    set x := blockBulkW M m Λ₀ lam S φ
    have h1 : 0 ≤ (1 - x ^ 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 - x) ^ 4 := by positivity
    nlinarith [show 8 * (1 + x ^ 4) - (1 + x) ^ 4 = 6 * (1 - x ^ 2) ^ 2 + (1 - x) ^ 4 by ring]
  calc ∫ φ, (1 + blockBulkW M m Λ₀ lam S φ) ^ 4 ∂gaussianMeasureOfCov C hC
      ≤ ∫ φ, 8 * (1 + (blockBulkW M m Λ₀ lam S φ) ^ 4) ∂gaussianMeasureOfCov C hC :=
        integral_mono hintL ((integrable_const 1).add hint4 |>.const_mul 8) hpt
    _ = 8 * (1 + ∫ φ, (blockBulkW M m Λ₀ lam S φ) ^ 4 ∂gaussianMeasureOfCov C hC) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hint4, integral_const, probReal_univ, one_smul]
    _ ≤ 8 * (1 + sqNeuStabConst ^ S.card) := by rw [h4eq]; linarith [hstab.2]

end

end SymmetryPhysics.QFT2D.Phi42D
