/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Two-Variable Complex Polydisc Analyticity & Complex Logarithm Stability

Provides the general two-variable complex analyticity engine used to establish joint real-analyticity
of the 4D `ℤ₂` gauge–Higgs infinite-volume free-energy density across the connected Fradkin–Shenker
domain:

1. **Complex Logarithm on `closedBall (1 : ℂ) (1 / 2)` (`norm_complex_log_sub_le`):**
   `slitPlane` membership and uniform Lipschitz bound `‖Complex.log u - Complex.log v‖ ≤ 2 * ‖u - v‖`.
2. **Coordinate Monomial Multilinear Maps (`prodMonom`):** Continuous multilinear maps on `ℂ × ℂ`
   evaluating to `h₁ ^ j * h₂ ^ (n - j)` on diagonal vectors with operator norm `≤ 1`.
3. **2D Cauchy Polydisc Theorem (`hasFPowerSeriesOnBall_polydisc`, `analyticAt_of_separate_holomorphic`):**
   Any `F : ℂ × ℂ → ℂ` continuous on `closedBall a R ×ˢ closedBall b R` (`R > 0`) and separately
   holomorphic on `ball a R` and `ball b R` admits an explicit convergent power series
   `HasFPowerSeriesOnBall` of radius `R` at `(a, b)`, hence `AnalyticAt ℂ F (a, b)`.
4. **2D Weierstrass Theorem (`analyticOnNhd_of_tendstoUniformlyOn_polydiscs`):** Any uniform limit
   of separately holomorphic functions on polydiscs inside an open set `Ω ⊆ ℂ × ℂ` satisfies
   `AnalyticOnNhd ℂ F Ω`.
5. **Real-Analytic Restriction (`analyticOnNhd_real_of_complex`):** Restricting `F : ℂ × ℂ → ℂ`
   satisfying `AnalyticOnNhd ℂ F Ω` to its real slice `U = {(x, y) | ((x : ℂ), (y : ℂ)) ∈ Ω}`
   yields `AnalyticOnNhd ℝ f U`, `AnalyticOn ℝ f U`, and `ContDiffOn ℝ ⊤ f U`.
-/

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

noncomputable section

/-! ### 1. Complex Logarithm Stability on `closedBall (1 : ℂ) (1 / 2)` -/

lemma mem_slitPlane_of_norm_sub_one_le_half {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hRe : |w.re - 1| ≤ 1 / 2 := by
    have h1 := Complex.abs_re_le_norm (w - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1
    exact h1.trans hw
  linarith [(abs_le.mp hRe).1]

lemma half_le_norm_of_norm_sub_one_le_half {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (1 - w)
  simp only [sub_sub_cancel, norm_one] at h
  rw [norm_sub_rev] at h
  linarith

/-- Uniform Lipschitz bound for `Complex.log` on the closed disk `closedBall (1 : ℂ) (1 / 2)`. -/
theorem norm_complex_log_sub_le {u v : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) (hv : ‖v - 1‖ ≤ 1 / 2) :
    ‖Complex.log u - Complex.log v‖ ≤ 2 * ‖u - v‖ := by
  have hConv : Convex ℝ (Metric.closedBall (1 : ℂ) (1 / 2)) := convex_closedBall 1 (1 / 2)
  have huM : u ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hvM : v ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  have hDiff : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ Complex.log w := fun w hw =>
    (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))).differentiableAt
  have hBound : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖deriv Complex.log w‖ ≤ 2 := fun w hw => by
    have hw' : ‖w - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    rw [(Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half hw')).deriv, norm_inv]
    have hHalf := half_le_norm_of_norm_sub_one_le_half hw'
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact hConv.norm_image_sub_le_of_norm_deriv_le hDiff hBound hvM huM

/-! ### 2. Coordinate Monomial Multilinear Maps on `ℂ × ℂ` -/

/-- The degree-`n` continuous multilinear map on `ℂ × ℂ` multiplying the first `j` first-coordinates
and the remaining `n - j` second-coordinates. -/
def prodMonom (n j : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ∏ i : Fin n, if i.1 < j then (v i).1 else (v i).2
      map_update_add' := fun v i x y => by
        classical
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hEq : ∀ (z : ℂ × ℂ),
            ∏ k ∈ Finset.univ.erase i, (if k.1 < j then (Function.update v i z k).1 else (Function.update v i z k).2) =
            ∏ k ∈ Finset.univ.erase i, (if k.1 < j then (v k).1 else (v k).2) := fun z =>
          Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hEq (x + y), hEq x, hEq y, Function.update_self, Function.update_self, Function.update_self]
        split_ifs <;> simp [add_mul]
      map_update_smul' := fun v i c x => by
        classical
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hEq : ∀ (z : ℂ × ℂ),
            ∏ k ∈ Finset.univ.erase i, (if k.1 < j then (Function.update v i z k).1 else (Function.update v i z k).2) =
            ∏ k ∈ Finset.univ.erase i, (if k.1 < j then (v k).1 else (v k).2) := fun z =>
          Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hEq (c • x), hEq x, Function.update_self, Function.update_self]
        split_ifs <;> simp [smul_eq_mul, mul_assoc] }
    1
    (fun v => by
      simp only [MultilinearMap.coe_mk, one_mul, norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
        split_ifs
        · exact le_max_left ‖(v i).1‖ ‖(v i).2‖
        · exact le_max_right ‖(v i).1‖ ‖(v i).2‖)

lemma norm_prodMonom_le_one (n j : ℕ) : ‖prodMonom n j‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

lemma prodMonom_apply_const {n j : ℕ} (hj : j ≤ n) (h : ℂ × ℂ) :
    prodMonom n j (fun _ => h) = h.1 ^ j * h.2 ^ (n - j) := by
  change (∏ i : Fin n, if i.1 < j then h.1 else h.2) = h.1 ^ j * h.2 ^ (n - j)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun i : Fin n => i.1 < j)).card = j := by
    have hBij : (Finset.univ.filter (fun i : Fin n => i.1 < j)).image Fin.val = Finset.range j := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hk => ⟨⟨k, lt_of_lt_of_le hk hj⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hBij, Finset.card_range]
  have h2 : (Finset.univ.filter (fun i : Fin n => ¬ i.1 < j)).card = n - j := by
    have hDisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < j))
        (Finset.univ.filter (fun i : Fin n => ¬ i.1 < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hUn : Finset.univ.filter (fun i : Fin n => i.1 < j) ∪
        Finset.univ.filter (fun i : Fin n => ¬ i.1 < j) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact iff_true_intro (em _)
    have hTot := congrArg Finset.card hUn
    rw [Finset.card_union_of_disjoint hDisj, h1, Finset.card_univ, Fintype.card_fin] at hTot
    omega
  rw [h1, h2]

/-! ### 3. Two-Variable Cauchy Polydisc Power Series Theorem -/

/-- Inner 1D Cauchy coefficient `c_k(ζ)` in the second variable on `C(b, R)`. -/
def innerCauchyCoeff (F : ℂ × ℂ → ℂ) (b : ℂ) (R : ℝ) (k : ℕ) (ζ : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ η in C(b, R), ((η - b) ^ (k + 1))⁻¹ * F (ζ, η)

/-- Double 2D Cauchy coefficient `c_{j, k}` on `C(a, R) × C(b, R)`. -/
def doubleCauchyCoeff (F : ℂ × ℂ → ℂ) (a b : ℂ) (R : ℝ) (j k : ℕ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * innerCauchyCoeff F b R k ζ

/-- Formal 2D Cauchy power series of `F : ℂ × ℂ → ℂ` on the polydisc of radius `R` at `(a, b)`. -/
def polydiscCauchySeries (F : ℂ × ℂ → ℂ) (a b : ℂ) (R : ℝ) :
    FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n => ∑ j ∈ Finset.range (n + 1), doubleCauchyCoeff F a b R j (n - j) • prodMonom n j

private lemma continuousOn_inv_pow_sphere (c : ℂ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ContinuousOn (fun w : ℂ => ((w - c) ^ (k + 1))⁻¹) (sphere c R) :=
  ((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀ fun w hw h0 => by
    have hwR : ‖w - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have h0' : (w - c) ^ (k + 1) = 0 := h0
    have := congrArg norm h0'; rw [norm_pow, hwR, norm_zero] at this
    exact (pow_ne_zero (k + 1) hR.ne') this

private lemma cauchyPowerSeries_apply_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (k : ℕ) (h : ℂ) :
    ((2 * π * I : ℂ)⁻¹ * ∮ w in C(c, R), ((w - c) ^ (k + 1))⁻¹ * f w) * h ^ k =
      cauchyPowerSeries f c R k (fun _ => h) := by
  rw [cauchyPowerSeries_apply]
  simp only [smul_eq_mul, mul_assoc]
  congr 1
  rw [mul_comm _ (h ^ k), ← circleIntegral.integral_const_mul]
  congr 1; funext w
  rw [div_pow, pow_succ, mul_inv, div_eq_mul_inv]; ring

private lemma norm_inv_two_pi_I_mul_circleIntegral_le {c : ℂ} {R M : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : ∀ w ∈ sphere c R, ‖g w‖ ≤ M) :
    ‖(2 * π * I : ℂ)⁻¹ * ∮ w in C(c, R), g w‖ ≤ R * M := by
  have hInt := circleIntegral.norm_integral_le_of_norm_le_const hR.le hg
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * π)⁻¹ * ‖∮ w in C(c, R), g w‖
      ≤ (2 * π)⁻¹ * (2 * π * R * M) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = R * M := by field_simp [Real.pi_ne_zero]

private lemma norm_innerCauchyCoeff_le {F : ℂ × ℂ → ℂ} {a b : ℂ} {R M : ℝ} (hR : 0 < R)
    (hBound : ∀ p ∈ closedBall a R ×ˢ closedBall b R, ‖F p‖ ≤ M) (k : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ closedBall a R) :
    ‖innerCauchyCoeff F b R k ζ‖ ≤ M / R ^ k := by
  unfold innerCauchyCoeff
  have hOn : ∀ η ∈ sphere b R, ‖((η - b) ^ (k + 1))⁻¹ * F (ζ, η)‖ ≤ M / R ^ (k + 1) := fun η hη => by
    have hηR : ‖η - b‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hη
    rw [norm_mul, norm_inv, norm_pow, hηR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hBound (ζ, η) ⟨hζ, sphere_subset_closedBall hη⟩) (pow_nonneg hR.le _)
  calc ‖(2 * π * I : ℂ)⁻¹ * ∮ η in C(b, R), ((η - b) ^ (k + 1))⁻¹ * F (ζ, η)‖
      ≤ R * (M / R ^ (k + 1)) := norm_inv_two_pi_I_mul_circleIntegral_le hR hOn
    _ = M / R ^ k := by rw [pow_succ']; field_simp [hR.ne']

private lemma norm_doubleCauchyCoeff_le {F : ℂ × ℂ → ℂ} {a b : ℂ} {R M : ℝ} (hR : 0 < R)
    (hBound : ∀ p ∈ closedBall a R ×ˢ closedBall b R, ‖F p‖ ≤ M) (j k : ℕ) :
    ‖doubleCauchyCoeff F a b R j k‖ ≤ M / R ^ (j + k) := by
  unfold doubleCauchyCoeff
  have hOn : ∀ ζ ∈ sphere a R, ‖((ζ - a) ^ (j + 1))⁻¹ * innerCauchyCoeff F b R k ζ‖ ≤ (M / R ^ k) / R ^ (j + 1) :=
    fun ζ hζ => by
      have hζR : ‖ζ - a‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      rw [norm_mul, norm_inv, norm_pow, hζR, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (norm_innerCauchyCoeff_le hR hBound k (sphere_subset_closedBall hζ)) (pow_nonneg hR.le _)
  calc ‖(2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * innerCauchyCoeff F b R k ζ‖
      ≤ R * ((M / R ^ k) / R ^ (j + 1)) := norm_inv_two_pi_I_mul_circleIntegral_le hR hOn
    _ = M / R ^ (j + k) := by rw [pow_succ', pow_add]; field_simp [hR.ne']

private lemma continuousOn_innerCauchyCoeff {F : ℂ × ℂ → ℂ} {a b : ℂ} {R : ℝ} (hR : 0 < R)
    (hCont : ContinuousOn F (closedBall a R ×ˢ closedBall b R)) (k : ℕ) :
    ContinuousOn (innerCauchyCoeff F b R k) (closedBall a R) := by
  have hComp : IsCompact (closedBall a R ×ˢ closedBall b R) :=
    (isCompact_closedBall a R).prod (isCompact_closedBall b R)
  have hUC := hComp.uniformContinuousOn_of_continuous hCont
  rw [Metric.continuousOn_iff]
  intro ζ₀ hζ₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hUCδ⟩ := hUC ((ε / 2) * R ^ k) (mul_pos (half_pos hε) (pow_pos hR k))
  refine ⟨δ, hδ, fun ζ hζ hDist => ?_⟩
  have hDiff : innerCauchyCoeff F b R k ζ - innerCauchyCoeff F b R k ζ₀ =
      (2 * π * I : ℂ)⁻¹ * ∮ η in C(b, R), ((η - b) ^ (k + 1))⁻¹ * (F (ζ, η) - F (ζ₀, η)) := by
    unfold innerCauchyCoeff
    have hPowCont := continuousOn_inv_pow_sphere b hR k
    have hInt1 : CircleIntegrable (fun η => ((η - b) ^ (k + 1))⁻¹ * F (ζ, η)) b R :=
      (hPowCont.mul (hCont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun η hη => ⟨hζ, sphere_subset_closedBall hη⟩))).circleIntegrable hR.le
    have hInt2 : CircleIntegrable (fun η => ((η - b) ^ (k + 1))⁻¹ * F (ζ₀, η)) b R :=
      (hPowCont.mul (hCont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun η hη => ⟨hζ₀, sphere_subset_closedBall hη⟩))).circleIntegrable hR.le
    rw [← mul_sub, ← circleIntegral.integral_sub hInt1 hInt2]
    congr 1; congr 1; funext η; ring
  rw [dist_eq_norm, hDiff]
  have hOn : ∀ η ∈ sphere b R, ‖((η - b) ^ (k + 1))⁻¹ * (F (ζ, η) - F (ζ₀, η))‖ ≤
      ((ε / 2) * R ^ k) / R ^ (k + 1) := by
    intro η hη
    have hηR : ‖η - b‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hη
    have hF : ‖F (ζ, η) - F (ζ₀, η)‖ ≤ (ε / 2) * R ^ k := by
      have hP : dist (ζ, η) (ζ₀, η) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hDist
      have hD := (hUCδ (ζ, η) ⟨hζ, sphere_subset_closedBall hη⟩ (ζ₀, η) ⟨hζ₀, sphere_subset_closedBall hη⟩ hP).le
      rwa [dist_eq_norm] at hD
    rw [norm_mul, norm_inv, norm_pow, hηR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hF (pow_nonneg hR.le _)
  calc ‖(2 * π * I : ℂ)⁻¹ * ∮ η in C(b, R), ((η - b) ^ (k + 1))⁻¹ * (F (ζ, η) - F (ζ₀, η))‖
      ≤ R * (((ε / 2) * R ^ k) / R ^ (k + 1)) := norm_inv_two_pi_I_mul_circleIntegral_le hR hOn
    _ = ε / 2 := by rw [pow_succ']; field_simp [hR.ne']
    _ < ε := half_lt_self hε

private lemma circleIntegral_sum_range (c : ℂ) (R : ℝ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ k, CircleIntegrable (g k) c R) :
    ∀ K : ℕ, CircleIntegrable (fun z => ∑ k ∈ Finset.range K, g k z) c R ∧
      (∮ z in C(c, R), ∑ k ∈ Finset.range K, g k z) = ∑ k ∈ Finset.range K, ∮ z in C(c, R), g k z
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨circleIntegrable_const 0 c R, by simp [circleIntegral]⟩
  | K + 1 => by
    obtain ⟨hIntK, hEqK⟩ := circleIntegral_sum_range c R g hg K
    have hSumEq : (fun z => ∑ k ∈ Finset.range (K + 1), g k z) =
        fun z => (∑ k ∈ Finset.range K, g k z) + g K z := funext fun z => Finset.sum_range_succ _ K
    rw [hSumEq]
    refine ⟨hIntK.add (hg K), ?_⟩
    rw [circleIntegral.integral_add hIntK (hg K), hEqK, Finset.sum_range_succ]

private lemma hasSum_doubleCauchyCoeff_second {F : ℂ × ℂ → ℂ} {a b : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hCont : ContinuousOn F (closedBall a R ×ˢ closedBall b R))
    (hDiff2 : ∀ ζ ∈ closedBall a R, DifferentiableOn ℂ (fun η => F (ζ, η)) (ball b R))
    {M : ℝ} (hBound : ∀ p ∈ closedBall a R ×ˢ closedBall b R, ‖F p‖ ≤ M)
    (j : ℕ) {h₂ : ℂ} (hh₂ : ‖h₂‖ < R) :
    HasSum (fun k => doubleCauchyCoeff F a b R j k * h₂ ^ k)
      ((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := hR
  set r : ℝ := ‖h₂‖ / (R : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hRpos.le
  have hr1 : r < 1 := (div_lt_one hRpos).mpr hh₂
  have hPointwise : ∀ ζ ∈ closedBall a R,
      HasSum (fun k => innerCauchyCoeff F b R k ζ * h₂ ^ k) (F (ζ, b + h₂)) := fun ζ hζ => by
    have hDCl : DiffContOnCl ℂ (fun η => F (ζ, η)) (ball b R) := by
      refine ⟨hDiff2 ζ hζ, ?_⟩
      rw [closure_ball b hRpos.ne']
      exact hCont.comp (continuousOn_const.prodMk continuousOn_id) (fun η hη => ⟨hζ, hη⟩)
    have hPS := hDCl.hasFPowerSeriesOnBall hR
    have hh₂Mem : h₂ ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hh₂)
    exact (hPS.hasSum hh₂Mem).congr_fun fun k =>
      cauchyPowerSeries_apply_eq (fun η => F (ζ, η)) b R k h₂
  have hTailBound : ∀ (ζ : ℂ), ζ ∈ closedBall a R → ∀ K : ℕ,
      ‖F (ζ, b + h₂) - ∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k‖ ≤
        M * r ^ K / (1 - r) := fun ζ hζ K => by
    have hTerm : ∀ k : ℕ, ‖innerCauchyCoeff F b R k ζ * h₂ ^ k‖ ≤ M * r ^ k := fun k => by
      rw [norm_mul, norm_pow]
      calc ‖innerCauchyCoeff F b R k ζ‖ * ‖h₂‖ ^ k
          ≤ (M / (R : ℝ) ^ k) * ‖h₂‖ ^ k :=
            mul_le_mul_of_nonneg_right (norm_innerCauchyCoeff_le hRpos hBound k hζ) (pow_nonneg (norm_nonneg _) _)
        _ = M * r ^ k := by simp only [r, div_pow]; ring
    have hSumR : HasSum (fun k : ℕ => M * r ^ (k + K)) (M * r ^ K / (1 - r)) := by
      have hG := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M * r ^ K)
      rw [← div_eq_mul_inv] at hG
      exact hG.congr_fun fun k => by rw [pow_add]; ring
    have hSubHasSum : HasSum (fun k : ℕ => innerCauchyCoeff F b R (k + K) ζ * h₂ ^ (k + K))
        (F (ζ, b + h₂) - ∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k) :=
      (hasSum_nat_add_iff' K).mpr (hPointwise ζ hζ)
    have hNormSumm : Summable (fun k : ℕ => ‖innerCauchyCoeff F b R (k + K) ζ * h₂ ^ (k + K)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hTerm (k + K)) hSumR.summable
    rw [← hSubHasSum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hNormSumm).trans
      ((hNormSumm.tsum_le_tsum (fun k => hTerm (k + K)) hSumR.summable).trans_eq hSumR.tsum_eq)
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hLim : Tendsto (fun K : ℕ => ((M * r ^ K / (1 - r)) / (R : ℝ) ^ j)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun K : ℕ => r ^ K) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa only [mul_zero, zero_div] using ((h0.const_mul M).div_const (1 - r)).div_const ((R : ℝ) ^ j)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLim.eventually (gt_mem_nhds hε))
    refine ⟨N, fun K hK => ?_⟩
    have hIntTerm : ∀ k : ℕ, CircleIntegrable (fun ζ => ((ζ - a) ^ (j + 1))⁻¹ * (innerCauchyCoeff F b R k ζ * h₂ ^ k)) a R := fun k =>
      ((continuousOn_inv_pow_sphere a hRpos j).mul
        (((continuousOn_innerCauchyCoeff hRpos hCont k).mono sphere_subset_closedBall).mul continuousOn_const)).circleIntegrable hRpos.le
    have hIntF : CircleIntegrable (fun ζ => ((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂)) a R :=
      ((continuousOn_inv_pow_sphere a hRpos j).mul
        (hCont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun ζ hζ => ⟨sphere_subset_closedBall hζ, by
            simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh₂.le⟩))).circleIntegrable hRpos.le
    have hSumCI := circleIntegral_sum_range a R
      (fun k ζ => ((ζ - a) ^ (j + 1))⁻¹ * (innerCauchyCoeff F b R k ζ * h₂ ^ k)) hIntTerm K
    have hPartEq : ∑ k ∈ Finset.range K, doubleCauchyCoeff F a b R j k * h₂ ^ k =
        (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ *
          (∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k) := by
      have hEach : ∀ k : ℕ, doubleCauchyCoeff F a b R j k * h₂ ^ k =
          (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * (innerCauchyCoeff F b R k ζ * h₂ ^ k) := fun k => by
        unfold doubleCauchyCoeff
        rw [mul_assoc, mul_comm _ (h₂ ^ k), ← circleIntegral.integral_const_mul]
        congr 1; congr 1; funext ζ; ring
      simp_rw [hEach, ← Finset.mul_sum]
      congr 1; rw [← hSumCI.2]; congr 1; funext ζ; rw [Finset.mul_sum]
    have hIntPart : CircleIntegrable (fun ζ => ((ζ - a) ^ (j + 1))⁻¹ *
        (∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k)) a R := by
      have hEq : (fun ζ => ((ζ - a) ^ (j + 1))⁻¹ * ∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k) =
          fun ζ => ∑ k ∈ Finset.range K, ((ζ - a) ^ (j + 1))⁻¹ * (innerCauchyCoeff F b R k ζ * h₂ ^ k) :=
        funext fun ζ => Finset.mul_sum _ _ _
      rw [hEq]; exact hSumCI.1
    rw [dist_eq_norm, norm_sub_rev, hPartEq, ← mul_sub, ← circleIntegral.integral_sub hIntF hIntPart]
    have hOn : ∀ ζ ∈ sphere a R,
        ‖((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂) - ((ζ - a) ^ (j + 1))⁻¹ *
            (∑ k ∈ Finset.range K, innerCauchyCoeff F b R k ζ * h₂ ^ k)‖ ≤
          (M * r ^ K / (1 - r)) / (R : ℝ) ^ (j + 1) := fun ζ hζ => by
      have hζR : ‖ζ - a‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      rw [← mul_sub, norm_mul, norm_inv, norm_pow, hζR, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hTailBound ζ (sphere_subset_closedBall hζ) K) (pow_nonneg hRpos.le _)
    have hEst := norm_inv_two_pi_I_mul_circleIntegral_le hRpos hOn
    have hSimp : (R : ℝ) * ((M * r ^ K / (1 - r)) / (R : ℝ) ^ (j + 1)) = (M * r ^ K / (1 - r)) / (R : ℝ) ^ j := by
      rw [pow_succ']; field_simp [hRpos.ne']
    exact (hEst.trans_eq hSimp).trans_lt (hN K hK)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (M / (R : ℝ) ^ j))
    rw [norm_mul, norm_pow]
    calc ‖doubleCauchyCoeff F a b R j k‖ * ‖h₂‖ ^ k
        ≤ (M / (R : ℝ) ^ (j + k)) * ‖h₂‖ ^ k :=
          mul_le_mul_of_nonneg_right (norm_doubleCauchyCoeff_le hRpos hBound j k) (pow_nonneg (norm_nonneg _) _)
      _ = (M / (R : ℝ) ^ j) * r ^ k := by simp only [r, pow_add, div_pow]; ring

private lemma hasSum_antidiagonal_of_hasSum_prod {E : Type*} [NormedAddCommGroup E]
    {f : ℕ × ℕ → E} {S : E} (hf : HasSum f S) (hNorm : Summable (fun p => ‖f p‖)) :
    HasSum (fun n : ℕ => ∑ jk ∈ Finset.antidiagonal n, f jk) S := by
  have hTriDisj : ∀ N : ℕ, (∑ n ∈ Finset.range N, ∑ jk ∈ Finset.antidiagonal n, f jk) =
      ∑ jk ∈ (Finset.range N).biUnion Finset.antidiagonal, f jk := fun N => by
    rw [Finset.sum_biUnion]
    intro m _ n _ hmn
    exact Finset.disjoint_left.mpr fun p h1 h2 =>
      hmn ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
  have hCofinal : Tendsto (fun N : ℕ => (Finset.range N).biUnion Finset.antidiagonal) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p => p.1 + p.2) + 1, fun N hN p hp => ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
    have hLe : p.1 + p.2 ≤ s.sup (fun q => q.1 + q.2) := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
    omega
  have hSumNorm : Summable (fun n : ℕ => ‖∑ jk ∈ Finset.antidiagonal n, f jk‖) := by
    have hBound : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖∑ jk ∈ Finset.antidiagonal n, f jk‖ ≤ ∑' p, ‖f p‖ := fun N => by
      calc ∑ n ∈ Finset.range N, ‖∑ jk ∈ Finset.antidiagonal n, f jk‖
          ≤ ∑ n ∈ Finset.range N, ∑ jk ∈ Finset.antidiagonal n, ‖f jk‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ = ∑ jk ∈ (Finset.range N).biUnion Finset.antidiagonal, ‖f jk‖ := by
            rw [Finset.sum_biUnion]
            intro m _ n _ hmn
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hmn ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
        _ ≤ ∑' p, ‖f p‖ := hNorm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    exact summable_of_sum_range_le (fun _ => norm_nonneg _) hBound
  rw [hasSum_iff_tendsto_nat_of_summable_norm hSumNorm]
  simpa only [hTriDisj, Function.comp_def] using hf.comp hCofinal

/-- **Two-Variable Cauchy Polydisc Power Series Theorem:** If `F : ℂ × ℂ → ℂ` is continuous on
`closedBall a R ×ˢ closedBall b R` (`R > 0`) and separately holomorphic on `ball a R` and `ball b R`,
then `polydiscCauchySeries F a b R` represents `F` on the open polydisc `ball (a, b) R`. -/
theorem hasFPowerSeriesOnBall_polydisc {F : ℂ × ℂ → ℂ} {a b : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hCont : ContinuousOn F (closedBall a R ×ˢ closedBall b R))
    (hDiff1 : ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => F (z, w)) (ball a R))
    (hDiff2 : ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => F (z, w)) (ball b R)) :
    HasFPowerSeriesOnBall F (polydiscCauchySeries F a b R) (a, b) R := by
  have hRpos : (0 : ℝ) < (R : ℝ) := hR
  have hComp : IsCompact (closedBall a R ×ˢ closedBall b R) :=
    (isCompact_closedBall a R).prod (isCompact_closedBall b R)
  have hNonempty : (closedBall a R ×ˢ closedBall b R).Nonempty :=
    ⟨(a, b), mem_closedBall_self hRpos.le, mem_closedBall_self hRpos.le⟩
  obtain ⟨pM, _, hpM⟩ := hComp.exists_isMaxOn hNonempty (continuous_norm.comp_continuousOn hCont)
  set M : ℝ := ‖F pM‖
  have hM : 0 ≤ M := norm_nonneg _
  have hBound : ∀ p ∈ closedBall a R ×ˢ closedBall b R, ‖F p‖ ≤ M := fun p hp => hpM hp
  have hLeRadius : (R : ℝ≥0∞) ≤ (polydiscCauchySeries F a b R).radius := by
    refine le_of_forall_lt fun x hx => ?_
    obtain ⟨y₀, rfl⟩ : ∃ y₀ : NNReal, (y₀ : ℝ≥0∞) = x :=
      ⟨x.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt (hx.trans_le le_top))⟩
    have hy₀R : (y₀ : ℝ) < (R : ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.mp hx)
    set y : NNReal := ⟨((y₀ : ℝ) + (R : ℝ)) / 2, by positivity⟩
    have hy₀y : (y₀ : ℝ≥0∞) < (y : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (by exact_mod_cast (show (y₀ : ℝ) < ((y₀ : ℝ) + (R : ℝ)) / 2 by linarith))
    have hxR : (y : ℝ) < (R : ℝ) := by change ((y₀ : ℝ) + (R : ℝ)) / 2 < (R : ℝ); linarith
    set q : ℝ := (y : ℝ) / (R : ℝ)
    have hq0 : 0 ≤ q := div_nonneg y.2 hRpos.le
    have hq1 : q < 1 := (div_lt_one hRpos).mpr hxR
    have hNormLe : ∀ n : ℕ, ‖polydiscCauchySeries F a b R n‖ * (y : ℝ) ^ n ≤ M * ((n + 1 : ℕ) : ℝ) * q ^ n := fun n => by
      have hSumNorm : ‖polydiscCauchySeries F a b R n‖ ≤ ((n + 1 : ℕ) : ℝ) * (M / (R : ℝ) ^ n) := by
        unfold polydiscCauchySeries
        calc ‖∑ j ∈ Finset.range (n + 1), doubleCauchyCoeff F a b R j (n - j) • prodMonom n j‖
            ≤ ∑ j ∈ Finset.range (n + 1), ‖doubleCauchyCoeff F a b R j (n - j) • prodMonom n j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (n + 1), (M / (R : ℝ) ^ n) := Finset.sum_le_sum fun j hj => by
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_smul]
              calc ‖doubleCauchyCoeff F a b R j (n - j)‖ * ‖prodMonom n j‖
                  ≤ (M / (R : ℝ) ^ (j + (n - j))) * 1 :=
                    mul_le_mul (norm_doubleCauchyCoeff_le hRpos hBound j (n - j)) (norm_prodMonom_le_one n j)
                      (norm_nonneg _) (div_nonneg hM (pow_nonneg hRpos.le _))
                _ = M / (R : ℝ) ^ n := by rw [mul_one, Nat.add_sub_of_le hjn]
          _ = ((n + 1 : ℕ) : ℝ) * (M / (R : ℝ) ^ n) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc ‖polydiscCauchySeries F a b R n‖ * (y : ℝ) ^ n
          ≤ (((n + 1 : ℕ) : ℝ) * (M / (R : ℝ) ^ n)) * (y : ℝ) ^ n := mul_le_mul_of_nonneg_right hSumNorm (pow_nonneg y.2 n)
        _ = M * ((n + 1 : ℕ) : ℝ) * q ^ n := by simp only [q, div_pow]; ring
    have hSummable : Summable (fun n : ℕ => M * ((n + 1 : ℕ) : ℝ) * q ^ n) := by
      have hG := summable_geometric_of_lt_one hq0 hq1
      have hProd := hG.mul_of_nonneg hG (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
      have hProdNorm : Summable (fun p : ℕ × ℕ => ‖q ^ p.1 * q ^ p.2‖) :=
        hProd.congr fun p => (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _))).symm
      have hDiagQ : Summable (fun n : ℕ => ∑ jk ∈ Finset.antidiagonal n, q ^ jk.1 * q ^ jk.2) :=
        (hasSum_antidiagonal_of_hasSum_prod hProd.hasSum hProdNorm).summable
      have hEq : (fun n : ℕ => M * ((n + 1 : ℕ) : ℝ) * q ^ n) =
          fun n => M * ∑ jk ∈ Finset.antidiagonal n, q ^ jk.1 * q ^ jk.2 := funext fun n => by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => q ^ j * q ^ k)]
        have hS : ∑ j ∈ Finset.range (n + 1), q ^ j * q ^ (n - j) = ((n + 1 : ℕ) : ℝ) * q ^ n := by
          calc ∑ j ∈ Finset.range (n + 1), q ^ j * q ^ (n - j)
              = ∑ _j ∈ Finset.range (n + 1), q ^ n := Finset.sum_congr rfl fun j hj => by
                rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            _ = ((n + 1 : ℕ) : ℝ) * q ^ n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hS]; ring
      rw [hEq]
      exact hDiagQ.mul_left M
    exact hy₀y.trans_le ((polydiscCauchySeries F a b R).le_radius_of_summable
      (Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg y.2 _)) hNormLe hSummable))
  refine ⟨hLeRadius, ENNReal.coe_pos.mpr hR, fun {h} hh => ?_⟩
  rcases h with ⟨h₁, h₂⟩
  have hhNorm : ‖(h₁, h₂)‖ < (R : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hh
    exact_mod_cast ENNReal.coe_lt_coe.mp hh
  have hh₁ : ‖h₁‖ < (R : ℝ) := (le_max_left ‖h₁‖ ‖h₂‖).trans_lt hhNorm
  have hh₂ : ‖h₂‖ < (R : ℝ) := (le_max_right ‖h₁‖ ‖h₂‖).trans_lt hhNorm
  set r₁ : ℝ := ‖h₁‖ / (R : ℝ); set r₂ : ℝ := ‖h₂‖ / (R : ℝ)
  have hr1_0 : 0 ≤ r₁ := div_nonneg (norm_nonneg _) hRpos.le
  have hr1_1 : r₁ < 1 := (div_lt_one hRpos).mpr hh₁
  have hr2_0 : 0 ≤ r₂ := div_nonneg (norm_nonneg _) hRpos.le
  have hr2_1 : r₂ < 1 := (div_lt_one hRpos).mpr hh₂
  have hSummableNorm : Summable (fun jk : ℕ × ℕ => ‖doubleCauchyCoeff F a b R jk.1 jk.2 * h₁ ^ jk.1 * h₂ ^ jk.2‖) := by
    refine Summable.of_nonneg_of_le (f := fun jk : ℕ × ℕ => M * r₁ ^ jk.1 * r₂ ^ jk.2)
      (fun _ => norm_nonneg _) (fun jk => ?_) ?_
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖doubleCauchyCoeff F a b R jk.1 jk.2‖ * ‖h₁‖ ^ jk.1 * ‖h₂‖ ^ jk.2
          ≤ (M / (R : ℝ) ^ (jk.1 + jk.2)) * ‖h₁‖ ^ jk.1 * ‖h₂‖ ^ jk.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (norm_doubleCauchyCoeff_le hRpos hBound jk.1 jk.2) (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _)
        _ = M * r₁ ^ jk.1 * r₂ ^ jk.2 := by simp only [r₁, r₂, pow_add, div_pow]; ring
    · have hS1 : Summable (fun j : ℕ => M * r₁ ^ j) := (summable_geometric_of_lt_one hr1_0 hr1_1).mul_left M
      have hS2 : Summable (fun k : ℕ => r₂ ^ k) := summable_geometric_of_lt_one hr2_0 hr2_1
      exact hS1.mul_of_nonneg hS2 (fun _ => mul_nonneg hM (pow_nonneg hr1_0 _)) (fun _ => pow_nonneg hr2_0 _)
  have hSummableProd : Summable (fun jk : ℕ × ℕ => doubleCauchyCoeff F a b R jk.1 jk.2 * h₁ ^ jk.1 * h₂ ^ jk.2) :=
    hSummableNorm.of_norm
  have hIter : HasSum (fun jk : ℕ × ℕ => doubleCauchyCoeff F a b R jk.1 jk.2 * h₁ ^ jk.1 * h₂ ^ jk.2)
      (F (a + h₁, b + h₂)) := by
    have hInner : ∀ j : ℕ, HasSum (fun k : ℕ => doubleCauchyCoeff F a b R j k * h₁ ^ j * h₂ ^ k)
        (((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂)) * h₁ ^ j) := fun j => by
      simpa only [mul_assoc, mul_comm (h₁ ^ j), mul_left_comm (h₁ ^ j)] using
        (hasSum_doubleCauchyCoeff_second hR hCont hDiff2 hBound j hh₂).mul_right (h₁ ^ j)
    have hOuter : HasSum (fun j : ℕ =>
        ((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂)) * h₁ ^ j)
        (F (a + h₁, b + h₂)) := by
      have hbMem : b + h₂ ∈ closedBall b R := by
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh₂.le
      have hDCl : DiffContOnCl ℂ (fun ζ => F (ζ, b + h₂)) (ball a R) := by
        refine ⟨hDiff1 (b + h₂) hbMem, ?_⟩
        rw [closure_ball a hRpos.ne']
        exact hCont.comp (continuousOn_id.prodMk continuousOn_const) (fun ζ hζ => ⟨hζ, hbMem⟩)
      have hPS := hDCl.hasFPowerSeriesOnBall hR
      have hh₁Mem : h₁ ∈ Metric.eball (0 : ℂ) R := by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
        exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hh₁)
      exact (hPS.hasSum hh₁Mem).congr_fun fun j =>
        cauchyPowerSeries_apply_eq (fun ζ => F (ζ, b + h₂)) a R j h₁
    exact hSummableProd.hasSum_iff.mpr (by
      rw [hSummableProd.tsum_prod' (fun j => (hInner j).summable)]
      have hEq : (fun j => ∑' k, doubleCauchyCoeff F a b R j k * h₁ ^ j * h₂ ^ k) =
          fun j => ((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, R), ((ζ - a) ^ (j + 1))⁻¹ * F (ζ, b + h₂)) * h₁ ^ j :=
        funext fun j => (hInner j).tsum_eq
      rw [hEq, hOuter.tsum_eq])
  have hDiag := hasSum_antidiagonal_of_hasSum_prod hIter hSummableNorm
  refine hDiag.congr_fun fun n => ?_
  simp only [polydiscCauchySeries, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => doubleCauchyCoeff F a b R j k * h₁ ^ j * h₂ ^ k)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [prodMonom_apply_const (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring

/-- **Two-Variable Analyticity From Separate Holomorphicity on a Polydisc.** -/
theorem analyticAt_of_separate_holomorphic {F : ℂ × ℂ → ℂ} {a b : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hCont : ContinuousOn F (closedBall a R ×ˢ closedBall b R))
    (hDiff1 : ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => F (z, w)) (ball a R))
    (hDiff2 : ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => F (z, w)) (ball b R)) :
    AnalyticAt ℂ F (a, b) :=
  (hasFPowerSeriesOnBall_polydisc hR hCont hDiff1 hDiff2).analyticAt

/-- **Two-Variable Weierstrass Theorem on Polydiscs:** If `F_n → F` uniformly on every polydisc
`closedBall a R ×ˢ closedBall b R ⊆ Ω` and each `F_n` is continuous on the polydisc and separately
holomorphic in each variable, then `F` is `AnalyticOnNhd ℂ` on `Ω`. -/
theorem analyticOnNhd_of_tendstoUniformlyOn_polydiscs {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {FSeq : ℕ → ℂ × ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hUnif : ∀ (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      TendstoUniformlyOn FSeq F atTop (closedBall a R ×ˢ closedBall b R))
    (hCont : ∀ n, ContinuousOn (FSeq n) Ω)
    (hDiff1 : ∀ n (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => FSeq n (z, w)) (ball a R))
    (hDiff2 : ∀ n (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => FSeq n (z, w)) (ball b R)) :
    AnalyticOnNhd ℂ F Ω := by
  rintro ⟨a, b⟩ hab
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hΩ (a, b) hab
  set R : ℝ≥0 := ⟨r / 2, by linarith⟩
  have hRpos : 0 < R := by exact_mod_cast (half_pos hr)
  have hSub : closedBall a R ×ˢ closedBall b R ⊆ Ω := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    apply hBall
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr),
      lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hr)⟩
  have hU := hUnif a b R hRpos hSub
  have hContF : ContinuousOn F (closedBall a R ×ˢ closedBall b R) :=
    hU.continuousOn (Eventually.of_forall fun n => (hCont n).mono hSub).frequently
  have hD1 : ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => F (z, w)) (ball a R) := fun w hw => by
    have hU1 : TendstoUniformlyOn (fun n z => FSeq n (z, w)) (fun z => F (z, w)) atTop (ball a R) := by
      rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
      intro ε hε; filter_upwards [hU ε hε] with n hn z hz
      exact hn (z, w) ⟨ball_subset_closedBall hz, hw⟩
    exact hU1.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => hDiff1 n a b R hRpos hSub w hw) isOpen_ball
  have hD2 : ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => F (z, w)) (ball b R) := fun z hz => by
    have hU2 : TendstoUniformlyOn (fun n w => FSeq n (z, w)) (fun w => F (z, w)) atTop (ball b R) := by
      rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
      intro ε hε; filter_upwards [hU ε hε] with n hn w hw
      exact hn (z, w) ⟨hz, ball_subset_closedBall hw⟩
    exact hU2.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => hDiff2 n a b R hRpos hSub z hz) isOpen_ball
  exact analyticAt_of_separate_holomorphic hRpos hContF hD1 hD2

/-! ### 4. Real-Analytic Restriction from `ℂ × ℂ` to `ℝ × ℝ` -/

/-- Continuous `ℝ`-linear embedding `ℝ × ℝ →L[ℝ] ℂ × ℂ`. -/
def ofRealProdCLM : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] lemma ofRealProdCLM_apply (p : ℝ × ℝ) : ofRealProdCLM p = ((p.1 : ℂ), (p.2 : ℂ)) := rfl

/-- If `F : ℂ × ℂ → ℂ` is `AnalyticOnNhd ℂ` on an open set `Ω ⊆ ℂ × ℂ` and `f : ℝ × ℝ → ℝ` agrees
with `(F ((x : ℂ), (y : ℂ))).re` on an open real set `U` mapping into `Ω`, then `f` is
real-analytic (`AnalyticOnNhd ℝ`, `AnalyticOn ℝ`) and smooth (`ContDiffOn ℝ ⊤`) on `U`. -/
theorem analyticOnNhd_real_of_complex {Ω : Set (ℂ × ℂ)}
    {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Ω)
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hUopen : IsOpen U)
    (hUsub : ∀ p ∈ U, ((p.1 : ℂ), (p.2 : ℂ)) ∈ Ω)
    (hAgree : ∀ p ∈ U, f p = (F ((p.1 : ℂ), (p.2 : ℂ))).re) :
    AnalyticOnNhd ℝ f U ∧ AnalyticOn ℝ f U ∧ ContDiffOn ℝ ⊤ f U := by
  have hNhd : AnalyticOnNhd ℝ f U := fun p hp => by
    have hFC : AnalyticAt ℂ F (ofRealProdCLM p) := hF _ (hUsub p hp)
    have hFR : AnalyticAt ℝ F (ofRealProdCLM p) := hFC.restrictScalars
    have hComp : AnalyticAt ℝ (fun q : ℝ × ℝ => Complex.reCLM (F (ofRealProdCLM q))) p :=
      (Complex.reCLM.analyticAt _).comp (hFR.comp (ofRealProdCLM.analyticAt p))
    exact hComp.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hUopen.mem_nhds hp, fun q hq => (hAgree q hq).symm⟩)
  exact ⟨hNhd, hNhd.analyticOn, hNhd.contDiffOn hUopen.uniqueDiffOn⟩

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
