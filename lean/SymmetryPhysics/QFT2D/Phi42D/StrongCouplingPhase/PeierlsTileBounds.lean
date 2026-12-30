/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.NeumannMartingale
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.NeumannSingleCell
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DominoJumpBound
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PartitionLowerBound

/-!
# Full-Torus Peierls Tile Bounds (`p_A` Barrier and `p_C` Domino Jump)

Combines the continuum `T²_N` Neumann martingale inequality (`NeumannMartingale`), the two
single-cell Neumann estimates (`NeumannSingleCell`), the Gaussian domino-jump bound
(`DominoJumpBound`), and the volume-uniform partition lower bound (`PartitionLowerBound`) to
establish the exact full-torus Peierls tile expectations for the rescaled double-well measure at
mass `m₀ = 1/32`:

1. `peierlsBarrierFn`, `peierlsJumpFn` — `[0, 1]`-valued globally Lipschitz observables with
   `t₁ * t₂ ≤ 0 → 1 ≤ peierlsBarrierFn a σ t₁ + peierlsBarrierFn a σ t₂ + peierlsJumpFn σ (t₂ - t₁)`.
2. `dw_all_cells_barrier_le` — all-cells barrier product expectation
   `≤ (peierlsBarrierConst m lam * exp (-(1/16) σ²))^{N²}`.
3. `dw_all_dominoes_jump_le` — all-dominoes jump product expectation
   `≤ (peierlsJumpConst m lam * exp (-(1/6) σ²))^{h * (2h)}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. `[0, 1]`-Valued Globally Lipschitz Peierls Observables -/

/-- Barrier observable `g_A(t) = min 1 (exp ((3/2) a (σ²/4 - t²)))` penalizing small `|φ̄_j| ≤ σ/2`. -/
def peierlsBarrierFn (a σ t : ℝ) : ℝ :=
  min 1 (Real.exp (((3 / 2 : ℝ) * a) * (σ ^ 2 / 4 - t ^ 2)))

/-- Domino-jump observable `g_C(t) = min 1 (exp ((3/16) (t² - σ²)))` penalizing jumps `|ξ_d| ≥ σ`. -/
def peierlsJumpFn (σ t : ℝ) : ℝ :=
  min 1 (Real.exp ((3 / 16 : ℝ) * (t ^ 2 - σ ^ 2)))

theorem measurable_peierlsBarrierFn (a σ : ℝ) : Measurable (peierlsBarrierFn a σ) :=
  measurable_const.min (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.sub (measurable_id.pow_const 2))))

theorem measurable_peierlsJumpFn (σ : ℝ) : Measurable (peierlsJumpFn σ) :=
  measurable_const.min (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const)))

theorem peierlsBarrierFn_nonneg (a σ t : ℝ) : 0 ≤ peierlsBarrierFn a σ t :=
  le_min zero_le_one (Real.exp_pos _).le

theorem peierlsBarrierFn_le_one (a σ t : ℝ) : peierlsBarrierFn a σ t ≤ 1 :=
  min_le_left _ _

theorem peierlsJumpFn_nonneg (σ t : ℝ) : 0 ≤ peierlsJumpFn σ t :=
  le_min zero_le_one (Real.exp_pos _).le

theorem peierlsJumpFn_le_one (σ t : ℝ) : peierlsJumpFn σ t ≤ 1 :=
  min_le_left _ _

theorem peierlsBarrierFn_even (a σ t : ℝ) : peierlsBarrierFn a σ (-t) = peierlsBarrierFn a σ t := by
  simp [peierlsBarrierFn]

theorem peierlsJumpFn_even (σ t : ℝ) : peierlsJumpFn σ (-t) = peierlsJumpFn σ t := by
  simp [peierlsJumpFn]

/-- Pointwise Peierls decomposition: whenever `t₁ * t₂ ≤ 0` and `0 < σ`, at least one of
`peierlsBarrierFn a σ t₁`, `peierlsBarrierFn a σ t₂`, or `peierlsJumpFn σ (t₂ - t₁)` equals `1`. -/
theorem peierls_indicator_le {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (t₁ t₂ : ℝ) (h : t₁ * t₂ ≤ 0) :
    1 ≤ peierlsBarrierFn a σ t₁ + peierlsBarrierFn a σ t₂ + peierlsJumpFn σ (t₂ - t₁) := by
  by_cases h1 : |t₁| ≤ σ / 2
  · have hb1 : peierlsBarrierFn a σ t₁ = 1 := by
      unfold peierlsBarrierFn; rw [min_eq_left]
      have : t₁ ^ 2 ≤ σ ^ 2 / 4 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg t₁) h1 2; linarith
      exact Real.one_le_exp (by nlinarith)
    linarith [peierlsBarrierFn_nonneg a σ t₂, peierlsJumpFn_nonneg σ (t₂ - t₁)]
  · by_cases h2 : |t₂| ≤ σ / 2
    · have hb2 : peierlsBarrierFn a σ t₂ = 1 := by
        unfold peierlsBarrierFn; rw [min_eq_left]
        have : t₂ ^ 2 ≤ σ ^ 2 / 4 := by
          rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg t₂) h2 2; linarith
        exact Real.one_le_exp (by nlinarith)
      linarith [peierlsBarrierFn_nonneg a σ t₁, peierlsJumpFn_nonneg σ (t₂ - t₁)]
    · push Not at h1 h2
      have hsq : σ ^ 2 ≤ (t₂ - t₁) ^ 2 := by
        have ht1 : σ ^ 2 / 4 ≤ t₁ ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) h1.le 2; rw [sq_abs] at this; linarith
        have ht2 : σ ^ 2 / 4 ≤ t₂ ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) h2.le 2; rw [sq_abs] at this; linarith
        nlinarith [sq_nonneg (|t₁| - |t₂|)]
      have hj : peierlsJumpFn σ (t₂ - t₁) = 1 := by
        unfold peierlsJumpFn; rw [min_eq_left]; exact Real.one_le_exp (by nlinarith)
      linarith [peierlsBarrierFn_nonneg a σ t₁, peierlsBarrierFn_nonneg a σ t₂]

/-- Global Lipschitz bound for `peierlsBarrierFn a σ` when `0 < a` and `0 < σ`. -/
theorem peierlsBarrierFn_lipschitz {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |peierlsBarrierFn a σ x - peierlsBarrierFn a σ y| ≤ L * |x - y| := by
  let s : ℝ := (3 / 2 : ℝ) * a
  have hs : 0 < s := by dsimp [s]; positivity
  let L : ℝ := 2 * s * (σ / 2 + 1 / (s * σ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  -- For nonnegative `u ≤ v`, prove `|f u - f v| ≤ L * (v - u)`
  have hnonneg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |peierlsBarrierFn a σ u - peierlsBarrierFn a σ v| ≤ L * (v - u) := by
    intro u v hu huv
    by_cases hv : v ≤ σ / 2
    · have hu' : u ≤ σ / 2 := huv.trans hv
      have h1 : peierlsBarrierFn a σ u = 1 := by
        unfold peierlsBarrierFn; rw [min_eq_left]; exact Real.one_le_exp (mul_nonneg (by linarith) (by nlinarith))
      have h2 : peierlsBarrierFn a σ v = 1 := by
        unfold peierlsBarrierFn; rw [min_eq_left]; exact Real.one_le_exp (mul_nonneg (by linarith) (by nlinarith))
      rw [h1, h2, sub_self, abs_zero]; exact mul_nonneg hL (by linarith)
    · push Not at hv
      let u' := max u (σ / 2)
      have hu'v : u' ≤ v := max_le huv hv.le
      have hfu : peierlsBarrierFn a σ u = Real.exp (s * (σ ^ 2 / 4 - u' ^ 2)) := by
        by_cases h : u ≤ σ / 2
        · have hu'_eq : u' = σ / 2 := max_eq_right h
          rw [hu'_eq, show σ ^ 2 / 4 - (σ / 2) ^ 2 = 0 by ring, mul_zero, Real.exp_zero]
          unfold peierlsBarrierFn; rw [min_eq_left]; exact Real.one_le_exp (mul_nonneg (by linarith) (by nlinarith))
        · push Not at h
          have hu'_eq : u' = u := max_eq_left h.le
          rw [hu'_eq]; unfold peierlsBarrierFn; rw [min_eq_right]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith))
      have hfv : peierlsBarrierFn a σ v = Real.exp (s * (σ ^ 2 / 4 - v ^ 2)) := by
        unfold peierlsBarrierFn; rw [min_eq_right]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith))
      rw [hfu, hfv]
      by_cases heq : u' = v
      · rw [heq, sub_self, abs_zero]; exact mul_nonneg hL (by linarith)
      · have hlt : u' < v := lt_of_le_of_ne hu'v heq
        let g : ℝ → ℝ := fun t => Real.exp (s * (σ ^ 2 / 4 - t ^ 2))
        have hderiv : ∀ t, HasDerivAt g (-(2 * s * t) * Real.exp (s * (σ ^ 2 / 4 - t ^ 2))) t := fun t => by
          have h1 : HasDerivAt (fun r => s * (σ ^ 2 / 4 - r ^ 2)) (s * (0 - 2 * t ^ (2 - 1))) t :=
            ((hasDerivAt_const t (σ ^ 2 / 4)).sub (hasDerivAt_pow 2 t)).const_mul s
          exact ((Real.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
        have hc_ge : σ / 2 ≤ c := (le_max_right u (σ / 2)).trans hc.1.le
        have hdiff : |g v - g u'| = |-(2 * s * c) * Real.exp (s * (σ ^ 2 / 4 - c ^ 2))| * (v - u') := by
          have : g v - g u' = (-(2 * s * c) * Real.exp (s * (σ ^ 2 / 4 - c ^ 2))) * (v - u') := by
            rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
          rw [this, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        rw [abs_sub_comm]; change |g v - g u'| ≤ L * (v - u); rw [hdiff]
        have hbd_c : |-(2 * s * c) * Real.exp (s * (σ ^ 2 / 4 - c ^ 2))| ≤ L := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by nlinarith), abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (s * (σ ^ 2 / 4 - c ^ 2)) ≤ Real.exp (-(s * σ * (c - σ / 2))) := by
            apply Real.exp_le_exp.mpr
            have hdif : s * (σ ^ 2 / 4 - c ^ 2) - -(s * σ * (c - σ / 2)) = -(s * (c - σ / 2) ^ 2) := by ring
            nlinarith [sq_nonneg (c - σ / 2)]
          have hstep1 : (c - σ / 2) * Real.exp (-(s * σ * (c - σ / 2))) ≤ 1 / (s * σ) := by
            have h1 := Real.add_one_le_exp (s * σ * (c - σ / 2))
            have h2 : s * σ * (c - σ / 2) ≤ Real.exp (s * σ * (c - σ / 2)) := by linarith
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
            nlinarith
          have hstep2 : (σ / 2) * Real.exp (-(s * σ * (c - σ / 2))) ≤ σ / 2 :=
            mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ s * σ * (c - σ / 2) := mul_nonneg (mul_nonneg hs.le hσ.le) (by linarith)
              linarith))
          have hcomb : c * Real.exp (s * (σ ^ 2 / 4 - c ^ 2)) ≤ σ / 2 + 1 / (s * σ) := by
            have h0 : c * Real.exp (s * (σ ^ 2 / 4 - c ^ 2)) ≤ c * Real.exp (-(s * σ * (c - σ / 2))) :=
              mul_le_mul_of_nonneg_left hexp_le (by linarith)
            linarith [show c * Real.exp (-(s * σ * (c - σ / 2))) =
              (σ / 2) * Real.exp (-(s * σ * (c - σ / 2))) + (c - σ / 2) * Real.exp (-(s * σ * (c - σ / 2))) by ring]
          dsimp only [L]; nlinarith
        have hvu' : v - u' ≤ v - u := by linarith [le_max_left u (σ / 2)]
        exact (mul_le_mul_of_nonneg_right hbd_c (sub_nonneg.mpr hu'v)).trans (mul_le_mul_of_nonneg_left hvu' hL)
  intro x y
  have heven : |peierlsBarrierFn a σ x - peierlsBarrierFn a σ y| =
      |peierlsBarrierFn a σ (|x|) - peierlsBarrierFn a σ (|y|)| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, peierlsBarrierFn_even]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, peierlsBarrierFn_even]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, peierlsBarrierFn_even, peierlsBarrierFn_even]
  rw [heven]
  rcases le_total |x| |y| with hxy | hxy
  · exact (hnonneg |x| |y| (abs_nonneg x) hxy).trans (mul_le_mul_of_nonneg_left
      (by rw [← abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub x y) hL)
  · rw [abs_sub_comm]
    exact (hnonneg |y| |x| (abs_nonneg y) hxy).trans (mul_le_mul_of_nonneg_left
      (by rw [← abs_of_nonneg (sub_nonneg.mpr hxy)]; exact abs_abs_sub_abs_le_abs_sub x y) hL)

/-- Global Lipschitz bound for `peierlsJumpFn σ` when `0 < σ`. -/
theorem peierlsJumpFn_lipschitz {σ : ℝ} (hσ : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |peierlsJumpFn σ x - peierlsJumpFn σ y| ≤ L * |x - y| := by
  let L : ℝ := (3 / 8 : ℝ) * σ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  have hnonneg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |peierlsJumpFn σ u - peierlsJumpFn σ v| ≤ L * (v - u) := by
    intro u v hu huv
    by_cases hu_ge : σ ≤ u
    · have hv_ge : σ ≤ v := hu_ge.trans huv
      have h1 : peierlsJumpFn σ u = 1 := by
        unfold peierlsJumpFn; rw [min_eq_left]; exact Real.one_le_exp (by nlinarith)
      have h2 : peierlsJumpFn σ v = 1 := by
        unfold peierlsJumpFn; rw [min_eq_left]; exact Real.one_le_exp (by nlinarith)
      rw [h1, h2, sub_self, abs_zero]; exact mul_nonneg hL (by linarith)
    · push Not at hu_ge
      let v' := min v σ
      have huv' : u ≤ v' := le_min huv hu_ge.le
      have hfu : peierlsJumpFn σ u = Real.exp ((3 / 16 : ℝ) * (u ^ 2 - σ ^ 2)) := by
        unfold peierlsJumpFn; rw [min_eq_right]; exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hfv : peierlsJumpFn σ v = Real.exp ((3 / 16 : ℝ) * (v' ^ 2 - σ ^ 2)) := by
        dsimp only [v']
        by_cases hv : v ≤ σ
        · rw [min_eq_left hv]; unfold peierlsJumpFn; rw [min_eq_right]; exact Real.exp_le_one_iff.mpr (by nlinarith)
        · push Not at hv; rw [min_eq_right hv.le, sub_self, mul_zero, Real.exp_zero]
          unfold peierlsJumpFn; rw [min_eq_left]; exact Real.one_le_exp (by nlinarith)
      rw [hfu, hfv]
      by_cases heq : u = v'
      · rw [heq, sub_self, abs_zero]; exact mul_nonneg hL (by linarith)
      · have hlt : u < v' := lt_of_le_of_ne huv' heq
        let g : ℝ → ℝ := fun t => Real.exp ((3 / 16 : ℝ) * (t ^ 2 - σ ^ 2))
        have hderiv : ∀ t, HasDerivAt g (((3 / 8 : ℝ) * t) * Real.exp ((3 / 16 : ℝ) * (t ^ 2 - σ ^ 2))) t := fun t => by
          have h1 : HasDerivAt (fun r => (3 / 16 : ℝ) * (r ^ 2 - σ ^ 2)) ((3 / 16 : ℝ) * (2 * t ^ (2 - 1) - 0)) t :=
            ((hasDerivAt_pow 2 t).sub (hasDerivAt_const t (σ ^ 2))).const_mul (3 / 16 : ℝ)
          exact ((Real.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
        have hc_nn : 0 ≤ c := hu.trans hc.1.le
        have hc_le : c ≤ σ := hc.2.le.trans (min_le_right v σ)
        have hdiff : |g v' - g u| = |((3 / 8 : ℝ) * c) * Real.exp ((3 / 16 : ℝ) * (c ^ 2 - σ ^ 2))| * (v' - u) := by
          have : g v' - g u = (((3 / 8 : ℝ) * c) * Real.exp ((3 / 16 : ℝ) * (c ^ 2 - σ ^ 2))) * (v' - u) := by
            rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
          rw [this, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        rw [abs_sub_comm]; change |g v' - g u| ≤ L * (v - u); rw [hdiff]
        have hbd_c : |((3 / 8 : ℝ) * c) * Real.exp ((3 / 16 : ℝ) * (c ^ 2 - σ ^ 2))| ≤ L := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))).trans (by dsimp [L]; linarith)
        have hv'v : v' - u ≤ v - u := by linarith [min_le_left v σ]
        exact (mul_le_mul_of_nonneg_right hbd_c (sub_nonneg.mpr huv')).trans (mul_le_mul_of_nonneg_left hv'v hL)
  intro x y
  have heven : |peierlsJumpFn σ x - peierlsJumpFn σ y| = |peierlsJumpFn σ (|x|) - peierlsJumpFn σ (|y|)| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, peierlsJumpFn_even]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, peierlsJumpFn_even]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, peierlsJumpFn_even, peierlsJumpFn_even]
  rw [heven]
  rcases le_total |x| |y| with hxy | hxy
  · exact (hnonneg |x| |y| (abs_nonneg x) hxy).trans (mul_le_mul_of_nonneg_left
      (by rw [← abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub x y) hL)
  · rw [abs_sub_comm]
    exact (hnonneg |y| |x| (abs_nonneg y) hxy).trans (mul_le_mul_of_nonneg_left
      (by rw [← abs_of_nonneg (sub_nonneg.mpr hxy)]; exact abs_abs_sub_abs_le_abs_sub x y) hL)

/-! ### 2. Full-Torus `2 Ũ`, All-Cells Barrier (`p_A`), and All-Dominoes Jump (`p_C`) Bounds -/

/-- Uniform prefactor for the all-cells Peierls barrier expectation `p_A` (independent of `σ, L`). -/
def peierlsBarrierConst (m lam : ℝ) : ℝ :=
  Real.exp (m ^ 2 / (2 * lam)) * Real.exp 3072 * neuBarrierConst

theorem peierlsBarrierConst_pos (m lam : ℝ) : 0 < peierlsBarrierConst m lam := by
  unfold peierlsBarrierConst; exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) neuBarrierConst_pos

/-- Uniform prefactor for the all-dominoes Peierls jump expectation `p_C` (independent of `σ, L`). -/
def peierlsJumpConst (m lam : ℝ) : ℝ :=
  Real.exp (m ^ 2 / lam) * Real.sqrt 2 * neuDwNelsonConst

theorem peierlsJumpConst_pos (m lam : ℝ) : 0 < peierlsJumpConst m lam := by
  unfold peierlsJumpConst; exact mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr zero_lt_two)) neuDwNelsonConst_pos

/-- **All-Cells `2 Ũ` Continuum Double-Well Nelson Bound on `T²_N`:**
`∫ exp (-2 * dwAction ...) ∂torusGFFMeasure N (1/32) ≤ (neuDwNelsonConst * exp ((1/300) σ²))^{N²}`. -/
theorem torus_dw_nelson_2_le {N : ℕ} (hN : 1 ≤ N) {σ a bTilde : ℝ}
    (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2) (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024) :
    let m₀ := dwRescaleMass
    have hNm0 : 0 < torusMass N m₀ := torusMass_pos hN dwRescaleMass_pos
    let lamTilde : ℝ := a / (2 * σ ^ 2)
    let cTilde : ℝ := a * σ ^ 2 / 2
    Integrable (fun ω => Real.exp (-2 * dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω))
      (torusGFFMeasure N hN m₀ dwRescaleMass_pos) ∧
    ∫ ω, Real.exp (-2 * dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω)
      ∂torusGFFMeasure N hN m₀ dwRescaleMass_pos ≤
      (neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2) := by
  intro m₀ hNm0 lamTilde cTilde
  have hm := torus_dw_barrier_martingale_le hN dwRescaleMass_pos (2 * lamTilde) (2 * bTilde) (2 * cTilde)
    le_rfl σ (B := neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) (mul_pos neuDwNelsonConst_pos (Real.exp_pos _)) (fun K => by
      have h1 := neu_dw_nelson_2_le hσ ha_lo ha_hi hb_lo hb_hi K
      have heq : (fun ω => Real.exp (-(2 * lamTilde * neuWick dwRescaleMass K 4 (fun _ => 1) ω -
          2 * bTilde * neuWick dwRescaleMass K 2 (fun _ => 1) ω + 2 * cTilde + 0 * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4)))) =
          fun ω => Real.exp (-(2 * (a / (2 * σ ^ 2) * neuWick (1 / 32) K 4 (fun _ => 1) ω -
            bTilde * neuWick (1 / 32) K 2 (fun _ => 1) ω + a * σ ^ 2 / 2))) := funext fun ω => by
        dsimp only [dwRescaleMass, lamTilde, cTilde]; congr 1; ring
      rw [heq]; exact h1)
  have hact_eq : (fun ω => Real.exp (-(dwAction (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (2 * lamTilde)) ((N : ℝ) ^ 2 * (2 * bTilde)) ((N : ℝ) ^ 2 * (2 * cTilde)) ω +
      0 * ∑ j : Fin N × Fin N, ((cellAvgRep N hN dwRescaleMass dwRescaleMass_pos j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))) =
      fun ω => Real.exp (-2 * dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω) := funext fun ω => by
    congr 1; unfold dwAction; ring
  simp only [zero_div, Real.exp_zero, one_mul] at hm
  rw [hact_eq] at hm
  exact hm

/-- **All-Cells Barrier Bound (`p_A`) on `T²_N`:**
under the rescaled continuum double-well measure on `T²_N`, the expectation of the product of
`peierlsBarrierFn a σ (φ̄_p)` over all `N²` unit cells is at most
`(peierlsBarrierConst m lam * exp (-(1/16) σ²))^{N²}`. -/
theorem dw_all_cells_barrier_le {N : ℕ} (hN : 1 ≤ N) {m lam σ a bTilde : ℝ}
    (_hm : 0 < m) (_hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass N dwRescaleMass) (torusMass_pos hN dwRescaleMass_pos)
        ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * (a * σ ^ 2 / 2))) :
    let m₀ := dwRescaleMass
    have hNm0 : 0 < torusMass N m₀ := torusMass_pos hN dwRescaleMass_pos
    let lamTilde : ℝ := a / (2 * σ ^ 2)
    let cTilde : ℝ := a * σ ^ 2 / 2
    have hlamN : 0 < (N : ℝ) ^ 2 * lamTilde := by dsimp [lamTilde]; positivity
    ∫ ω, (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω))
      ∂dwMeasure (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ≤
      (peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) ^ (N ^ 2) := by
  intro m₀ hNm0 lamTilde cTilde hlamN
  let s : ℝ := (3 / 2 : ℝ) * a
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hmart := torus_dw_barrier_martingale_le hN dwRescaleMass_pos lamTilde bTilde cTilde hs σ
    (B := neuBarrierConst * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) (mul_pos neuBarrierConst_pos (Real.exp_pos _)) (fun K => by
      have h1 := neu_barrier_bound_le hσ ha_lo ha_hi hb_lo hb_hi K
      have heq : (fun ω => Real.exp (-(lamTilde * neuWick dwRescaleMass K 4 (fun _ => 1) ω -
          bTilde * neuWick dwRescaleMass K 2 (fun _ => 1) ω + cTilde + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4)))) =
          fun ω => Real.exp (-(a / (2 * σ ^ 2) * neuWick (1 / 32) K 4 (fun _ => 1) ω -
            bTilde * neuWick (1 / 32) K 2 (fun _ => 1) ω + a * σ ^ 2 / 2) + (3 / 2 : ℝ) * a * (σ ^ 2 / 4 - (2 * ω (0, 0)) ^ 2)) :=
        funext fun ω => by dsimp only [dwRescaleMass, lamTilde, cTilde, s]; congr 1; ring
      rw [heq]; exact h1)
  have hZpos := dwPartition_pos (torusMass N m₀) hNm0 hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)
  rw [integral_dwMeasure_eq]; simp_rw [mul_comm (Real.exp _)]
  have hprod_le : ∀ ω, (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω)) *
      Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω) ≤
      Real.exp (-(dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω +
        s * ∑ j : Fin N × Fin N, ((cellAvgRep N hN m₀ dwRescaleMass_pos j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4))) := fun ω => by
    have h1 : (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω)) ≤
        ∏ p : Fin N × Fin N, Real.exp (s * (σ ^ 2 / 4 - (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω) ^ 2)) :=
      Finset.prod_le_prod (fun _ _ => peierlsBarrierFn_nonneg _ _ _) fun _ _ => min_le_right _ _
    rw [← Real.exp_sum] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]; have : ∑ p : Fin N × Fin N, (σ ^ 2 / 4 - (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω) ^ 2) =
        -(∑ p : Fin N × Fin N, ((cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω) ^ 2 - σ ^ 2 / 4)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; linarith [show s * -(∑ p : Fin N × Fin N, ((cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω) ^ 2 - σ ^ 2 / 4)) =
      -(s * ∑ p : Fin N × Fin N, ((cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω) ^ 2 - σ ^ 2 / 4)) by ring]
  have hint_exp : Integrable (fun ω => Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω))
      (gffMeasure (torusMass N m₀) hNm0) :=
    (integrable_exp_neg_dwAction (torusMass N m₀) hNm0 hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) zero_le_one).1.congr
      (Eventually.of_forall fun ω => by simp only [neg_one_mul])
  have hint_lhs : Integrable (fun ω =>
      (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω)) *
      Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω))
      (gffMeasure (torusMass N m₀) hNm0) := by
    refine hint_exp.mono'
      ((Finset.measurable_prod _ fun p _ => (measurable_peierlsBarrierFn a σ).comp
        (measurable_cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1)).mul
        (Real.continuous_exp.measurable.comp (measurable_dwAction _ _ _ _ _).neg)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => peierlsBarrierFn_nonneg _ _ _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          ((Finset.prod_le_prod (fun _ _ => peierlsBarrierFn_nonneg _ _ _) (fun _ _ => peierlsBarrierFn_le_one _ _ _)).trans_eq (by simp)))
  have hnum : ∫ ω, (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω)) *
      Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω)
      ∂gffMeasure (torusMass N m₀) hNm0 ≤
      (Real.exp 3072 * (neuBarrierConst * Real.exp (-(1 / 16 : ℝ) * σ ^ 2))) ^ (N ^ 2) := by
    refine (integral_mono hint_lhs hmart.1 hprod_le).trans (hmart.2.trans ?_)
    refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (mul_nonneg neuBarrierConst_pos.le (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_nonneg neuBarrierConst_pos.le (Real.exp_pos _).le)) _
    dsimp [s, m₀, dwRescaleMass]; norm_num; linarith
  have hZinv : (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ ≤
      (Real.exp (m ^ 2 / (2 * lam))) ^ (N ^ 2) := by
    have h1 : (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ ≤
        (Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))))⁻¹ := inv_anti₀ (Real.exp_pos _) hZ
    refine h1.trans_eq ?_; rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ *
        ∫ ω, (∏ p : Fin N × Fin N, peierlsBarrierFn a σ (cellAvgRep N hN m₀ dwRescaleMass_pos p.1.1 p.2.1 ω)) *
          Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω)
          ∂gffMeasure (torusMass N m₀) hNm0
      ≤ (Real.exp (m ^ 2 / (2 * lam))) ^ (N ^ 2) *
          (Real.exp 3072 * (neuBarrierConst * Real.exp (-(1 / 16 : ℝ) * σ ^ 2))) ^ (N ^ 2) :=
        mul_le_mul hZinv hnum (integral_nonneg fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => peierlsBarrierFn_nonneg _ _ _) (Real.exp_pos _).le) (by positivity)
    _ = (peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) ^ (N ^ 2) := by
        rw [← mul_pow]; congr 1; unfold peierlsBarrierConst; ring

/-- **All-Dominoes Jump Bound (`p_C`) on `T²_{2h}`:**
under the rescaled continuum double-well measure on `T²_{2h}`, the expectation of the product of
`peierlsJumpFn σ (ξ_d)` over all `h * (2h)` horizontal dominoes is at most
`(peierlsJumpConst m lam * exp (-(1/6) σ²))^{h * (2h)}`. -/
theorem dw_all_dominoes_jump_le {h : ℕ} (hh : 1 ≤ h) {m lam σ a bTilde : ℝ}
    (_hm : 0 < m) (_hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 * h : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * h) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * h : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * h : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * h : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))) :
    have hNm0 : 0 < torusMass (2 * h) dwRescaleMass := torusMass_pos (by omega) dwRescaleMass_pos
    have hlamN : 0 < ((2 * h : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    ∫ ω, (∏ d : Fin h × Fin (2 * h), peierlsJumpFn σ (dominoJumpRep h hh dwRescaleMass dwRescaleMass_pos d.1.1 d.2.1 ω))
      ∂dwMeasure (torusMass (2 * h) dwRescaleMass) hNm0 (((2 * h : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
        (((2 * h : ℕ) : ℝ) ^ 2 * bTilde) (((2 * h : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) ≤
      (peierlsJumpConst m lam * Real.exp (-(1 / 6 : ℝ) * σ ^ 2)) ^ (h * (2 * h)) := by
  intro hNm0 hlamN
  let N := 2 * h
  have hN : 1 ≤ N := by omega
  let m₀ := dwRescaleMass
  let lamTilde : ℝ := a / (2 * σ ^ 2)
  let cTilde : ℝ := a * σ ^ 2 / 2
  let μ := gffMeasure (torusMass N m₀) hNm0
  let F : GFFSample → ℝ := fun ω => ∏ d : Fin h × Fin N, peierlsJumpFn σ (dominoJumpRep h hh m₀ dwRescaleMass_pos d.1.1 d.2.1 ω)
  let G : GFFSample → ℝ := fun ω => Real.exp (-dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω)
  have hF_m : Measurable F := Finset.measurable_prod _ fun d _ =>
    (measurable_peierlsJumpFn σ).comp (measurable_dominoJumpRep h hh m₀ dwRescaleMass_pos d.1.1 d.2.1)
  have hG_m : Measurable G := Real.continuous_exp.measurable.comp (measurable_dwAction _ _ _ _ _).neg
  have hF_L2 : MemLp F 2 μ :=
    (memLp_two_iff_integrable_sq hF_m.aestronglyMeasurable).mpr
      ((integrable_const (1 : ℝ)).mono' (hF_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle1 : F ω ≤ 1 := (Finset.prod_le_prod (fun _ _ => peierlsJumpFn_nonneg _ _) (fun _ _ => peierlsJumpFn_le_one _ _)).trans_eq (by simp)
        have hnn : 0 ≤ F ω := Finset.prod_nonneg fun _ _ => peierlsJumpFn_nonneg _ _
        nlinarith))
  have hnel2 := torus_dw_nelson_2_le hN hσ ha_lo ha_hi hb_lo hb_hi
  have hG_sq_eq : ∀ ω, (G ω) ^ 2 = Real.exp (-2 * dwAction (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω) := fun ω => by
    dsimp only [G]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hG_L2 : MemLp G 2 μ :=
    (memLp_two_iff_integrable_sq hG_m.aestronglyMeasurable).mpr
      (hnel2.1.congr (Eventually.of_forall fun ω => (hG_sq_eq ω).symm))
  have hG_sq : ∫ ω, (G ω) ^ 2 ∂μ ≤ (neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2) := by
    simp_rw [hG_sq_eq]; exact hnel2.2
  have hF_sq : ∫ ω, (F ω) ^ 2 ∂μ ≤ (2 * Real.exp (-(3 / 8 : ℝ) * σ ^ 2)) ^ (h * N) := by
    have hpt : ∀ ω, ENNReal.ofReal ((F ω) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * σ ^ 2 * ((h * N : ℕ) : ℝ))) *
          ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : Fin h × Fin N, (dominoJumpRep h hh m₀ dwRescaleMass_pos d.1.1 d.2.1 ω) ^ 2)) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : F ω ≤ Real.exp ((3 / 16 : ℝ) * ∑ d : Fin h × Fin N, ((dominoJumpRep h hh m₀ dwRescaleMass_pos d.1.1 d.2.1 ω) ^ 2 - σ ^ 2)) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod (fun _ _ => peierlsJumpFn_nonneg _ _) fun _ _ => min_le_right _ _
      have h2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => peierlsJumpFn_nonneg _ _) h1 2
      refine h2.trans ?_
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring_nf; linarith
    have hlint := lintegral_mono (μ := μ) hpt
    have hm_rhs : Measurable (fun ω => ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) *
        ∑ d : Fin h × Fin N, (dominoJumpRep h hh m₀ dwRescaleMass_pos d.1.1 d.2.1 ω) ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun d _ => (measurable_dominoJumpRep _ _ _ _ _ _).pow_const 2)))
    rw [lintegral_const_mul _ hm_rhs] at hlint
    have hdom := torus_domino_jump_gff_le hh dwRescaleMass_pos
    have hlint2 : ∫⁻ ω, ENNReal.ofReal ((F ω) ^ 2) ∂μ ≤
        ENNReal.ofReal ((2 * Real.exp (-(3 / 8 : ℝ) * σ ^ 2)) ^ (h * N)) := by
      refine hlint.trans ((mul_le_mul' le_rfl hdom).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, mul_comm]
      congr 1; congr 1; congr 1; push_cast; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hF_L2.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)] at hlint2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint2
  have hnorm_sq : ∀ {H : GFFSample → ℝ} (hH : MemLp H 2 μ), ‖hH.toLp H‖ ^ 2 = ∫ ω, (H ω) ^ 2 ∂μ := fun {H} hH => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hH.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, sq])
  have hcs : ∫ ω, F ω * G ω ∂μ ≤ Real.sqrt (∫ ω, (F ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (G ω) ^ 2 ∂μ) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (hF_L2.toLp F) (hG_L2.toLp G))
    have hin : inner ℝ (hF_L2.toLp F) (hG_L2.toLp G) = ∫ ω, F ω * G ω ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hF_L2.coeFn_toLp, hG_L2.coeFn_toLp] with ω ha hb
      rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hin, ← Real.sqrt_sq (norm_nonneg (hF_L2.toLp F)), ← Real.sqrt_sq (norm_nonneg (hG_L2.toLp G)),
      hnorm_sq hF_L2, hnorm_sq hG_L2] at h1
    exact h1
  have hsqrt_pow : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := fun x n hx => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
  have hN2 : N ^ 2 = 2 * (h * N) := by dsimp [N]; ring
  have hZinv : (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ ≤
      (Real.exp (m ^ 2 / lam)) ^ (h * N) := by
    have h1 : (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ ≤
        (Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))))⁻¹ := inv_anti₀ (Real.exp_pos _) hZ
    refine h1.trans_eq ?_; rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    congr 1; dsimp [N]; push_cast; ring
  rw [integral_dwMeasure_eq]; simp_rw [mul_comm (Real.exp _)]
  calc (dwPartition (torusMass N m₀) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ *
        ∫ ω, F ω * G ω ∂μ
      ≤ (Real.exp (m ^ 2 / lam)) ^ (h * N) *
          (Real.sqrt ((2 * Real.exp (-(3 / 8 : ℝ) * σ ^ 2)) ^ (h * N)) *
            Real.sqrt ((neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2))) :=
        mul_le_mul hZinv (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hF_sq) (Real.sqrt_le_sqrt hG_sq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (integral_nonneg fun ω => mul_nonneg (Finset.prod_nonneg fun _ _ => peierlsJumpFn_nonneg _ _) (Real.exp_pos _).le)
          (by positivity)
    _ ≤ (peierlsJumpConst m lam * Real.exp (-(1 / 6 : ℝ) * σ ^ 2)) ^ (h * N) := by
        have hsq_n : Real.sqrt ((neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2)) =
            (neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (h * N) := by
          rw [hN2, mul_comm 2 (h * N), pow_mul, Real.sqrt_sq (pow_nonneg (mul_nonneg neuDwNelsonConst_pos.le (Real.exp_pos _).le) _)]
        rw [hsqrt_pow _ _ (by positivity), hsq_n,
          Real.sqrt_mul zero_le_two, ← Real.exp_half, ← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg neuDwNelsonConst_pos.le (Real.exp_pos _).le))) ?_ _
        have hrew : Real.exp (m ^ 2 / lam) * (Real.sqrt 2 * Real.exp (-(3 / 8 : ℝ) * σ ^ 2 / 2) *
            (neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2))) =
            peierlsJumpConst m lam * Real.exp (-(3 / 8 : ℝ) * σ ^ 2 / 2 + (1 / 300 : ℝ) * σ ^ 2) := by
          unfold peierlsJumpConst; rw [Real.exp_add]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])) (peierlsJumpConst_pos m lam).le

end

end SymmetryPhysics.QFT2D.Phi42D
