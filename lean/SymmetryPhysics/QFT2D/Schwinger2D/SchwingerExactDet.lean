/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetBounds
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetSchur
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# 2D Schwinger Model (`QED₂`): Exact Non-Perturbative All-Orders Fermion Determinant on `T²`

Derives the exact all-orders UV-cutoff limit (`K → ∞`) of the finite-mode Euclidean Dirac
determinant `det(D_K(A)) / det(D_K(0))` — and equivalently the Matthews–Salam Grassmann/Berezin
path integral — directly from `diracModeMat` for EVERY coupling `e ∈ ℝ` (with NO small-coupling
restriction!):

1. **Entire-Function Vitali Convergence (`tendsto_entire_of_circle_and_bound`):**
   If entire functions `f_K : ℂ → ℂ` are uniformly bounded on every circle `C(0, R)` and converge
   pointwise to `1` on a small circle `C(0, r₀)`, then `f_K z → 1` for every `z ∈ ℂ`.
2. **All-Coupling Convergence of the 4-Regularized Carleman Determinant
   (`tendsto_carlemanDet4_chiralTMat_one`):**
   Combines the small-disk trace-log series (`carlemanDet4_eq_exp_tsum`), all-orders `n ≥ 3` loop
   vanishing (`tendsto_chiralTMat_trace_pow_zero`), uniform Schatten-3 domination
   (`norm_trace_chiralTMat_pow_le`), and uniform Hilbert–Schmidt entire growth
   (`norm_carlemanDet4_le` + `hsNormSq_chiralTMat_sq_le`) to prove
   `carlemanDet4 z (chiralTMat K Ahat) → 1` as `K → ∞` for EVERY `z ∈ ℂ`.
3. **Exact Non-Perturbative All-Orders Regulated Fermion Determinant Theorem
   (`tendsto_exactRegDiracDet_hodge`, `tendsto_exactRegBerezinDet_hodge`):**
   For EVERY `e : ℝ`, EVERY finite `F ⊆ ℤ² \ {(0, 0)}`, and EVERY real Hodge gauge potential
   `A = dχ + *dφ` supported on `F`, the counterterm-renormalized exact finite-mode Dirac
   determinant ratio (equivalently the Matthews–Salam Berezin path integral ratio) converges to
   `exp(-(e² / (2π)) ∑_{m ∈ F} ‖qC m‖² ‖φ̂_m‖²)` as `K → ∞`, exact to all orders in `e A` and
   manifestly independent of the pure-gauge potential `χ`.

**Scope:** Applies to finite-mode zero-flux Hodge potentials `A = dχ + *dφ` supported on
`F ⊆ ℤ² \ {(0, 0)}` with antiperiodic fermion boundary conditions; flat connections (`k = (0, 0)`
harmonic modes) and nonzero topological flux / instanton sectors (with Dirac zero modes) on `T²`
are excluded.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate ENNReal NNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Entire-Function Vitali Convergence Theorem -/

/-- **Entire-Function Vitali Convergence Theorem:**
if `f : ℕ → ℂ → ℂ` are entire functions uniformly bounded on every circle `C(0, R)` (`R > 0`) and
converging pointwise to `1` on a small circle `C(0, r₀)` (`r₀ > 0`), then `f K z → 1` as `K → ∞`
for EVERY `z ∈ ℂ`. -/
theorem tendsto_entire_of_circle_and_bound (f : ℕ → ℂ → ℂ)
    (hdiff : ∀ K, Differentiable ℂ (f K))
    (hbd : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∀ w : ℂ, ‖w‖ = R → ‖f K w‖ ≤ M)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcircle : ∀ w : ℂ, ‖w‖ = r₀ → Tendsto (fun K : ℕ => f K w) atTop (nhds 1)) :
    ∀ z : ℂ, Tendsto (fun K : ℕ => f K z) atTop (nhds 1) := by
  intro z
  let R : ℝ := 2 * ‖z‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
  let r₀nn : ℝ≥0 := ⟨r₀, hr₀.le⟩
  obtain ⟨M, hM_nn, hM⟩ := hbd R hR_pos
  obtain ⟨M₀, _, hM₀⟩ := hbd r₀ hr₀
  have hseries_eq : ∀ (K n : ℕ),
      cauchyPowerSeries (f K) 0 R n (fun _ => z) = cauchyPowerSeries (f K) 0 r₀ n (fun _ => z) := by
    intro K n
    have hpR := (hdiff K).hasFPowerSeriesOnBall 0 (R := Rnn) (by exact_mod_cast hR_pos)
    have hpr := (hdiff K).hasFPowerSeriesOnBall 0 (R := r₀nn) (by exact_mod_cast hr₀)
    have heq := hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hpr.hasFPowerSeriesAt
    exact congrFun (congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => ⇑(p n)) heq) (fun _ => z)
  have hval_tsum : ∀ K : ℕ, f K z = ∑' n : ℕ, cauchyPowerSeries (f K) 0 R n (fun _ => z) := fun K => by
    have hpR := (hdiff K).hasFPowerSeriesOnBall 0 (R := Rnn) (by exact_mod_cast hR_pos)
    have hs := hpR.hasSum (y := z) (by simp)
    have heq : f K z = ∑' n : ℕ, cauchyPowerSeries (f K) 0 (Rnn : ℝ) n (fun _ => z) := by
      simpa only [zero_add] using hs.tsum_eq.symm
    exact heq
  have h1_tsum : (1 : ℂ) = ∑' n : ℕ, cauchyPowerSeries (fun _ : ℂ => (1 : ℂ)) 0 r₀ n (fun _ => z) := by
    have hp1 := (differentiable_const (1 : ℂ)).hasFPowerSeriesOnBall 0 (R := r₀nn)
      (by exact_mod_cast hr₀)
    have hs := hp1.hasSum (y := z) (by simp)
    have heq : (1 : ℂ) = ∑' n : ℕ, cauchyPowerSeries (fun _ : ℂ => (1 : ℂ)) 0 (r₀nn : ℝ) n (fun _ => z) :=
      hs.tsum_eq.symm
    exact heq
  have hterm_lim : ∀ n : ℕ,
      Tendsto (fun K : ℕ => cauchyPowerSeries (f K) 0 R n (fun _ => z)) atTop
        (nhds (cauchyPowerSeries (fun _ : ℂ => (1 : ℂ)) 0 r₀ n (fun _ => z))) := by
    intro n
    simp_rw [hseries_eq _ n, cauchyPowerSeries_apply]
    refine Tendsto.const_smul ?_ _
    unfold circleIntegral
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (‖z‖ / r₀) ^ n * M₀)
      (Eventually.of_forall fun K => ?_) ?_ intervalIntegrable_const ?_
    · have hnz : ∀ θ : ℝ, circleMap 0 r₀ θ - 0 ≠ 0 := fun θ => by
        rw [sub_zero]
        have hn : ‖circleMap 0 r₀ θ‖ = r₀ := by simpa [norm_circleMap_zero] using abs_of_pos hr₀
        exact norm_pos_iff.mp (by rw [hn]; exact hr₀)
      have hcont : Continuous (fun θ : ℝ =>
          deriv (circleMap 0 r₀) θ •
            ((z / (circleMap 0 r₀ θ - 0)) ^ n • ((circleMap 0 r₀ θ - 0)⁻¹ • f K (circleMap 0 r₀ θ)))) := by
        have hderiv : deriv (circleMap 0 r₀) = fun θ => circleMap 0 r₀ θ * Complex.I :=
          funext fun θ => deriv_circleMap 0 r₀ θ
        rw [hderiv]
        exact ((continuous_circleMap 0 r₀).mul continuous_const).smul
          ((((continuous_const.div ((continuous_circleMap 0 r₀).sub continuous_const) hnz).pow n).smul
            ((((continuous_circleMap 0 r₀).sub continuous_const).inv₀ hnz).smul
              ((hdiff K).continuous.comp (continuous_circleMap 0 r₀)))))
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun K => Eventually.of_forall fun θ _ => ?_
      have hnorm_c : ‖circleMap 0 r₀ θ‖ = r₀ := by
        simpa [norm_circleMap_zero] using abs_of_pos hr₀
      dsimp only
      rw [deriv_circleMap, sub_zero, norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_I,
        mul_one, hnorm_c, norm_pow, norm_div, hnorm_c, norm_inv, hnorm_c,
        show r₀ * ((‖z‖ / r₀) ^ n * (r₀⁻¹ * ‖f K (circleMap 0 r₀ θ)‖)) =
          (‖z‖ / r₀) ^ n * ‖f K (circleMap 0 r₀ θ)‖ by field_simp [hr₀.ne']]
      exact mul_le_mul_of_nonneg_left (hM₀ K _ hnorm_c) (by positivity)
    · refine Eventually.of_forall fun θ _ => ?_
      have hnorm_c : ‖circleMap 0 r₀ θ‖ = r₀ := by
        simpa [norm_circleMap_zero] using abs_of_pos hr₀
      exact (((hcircle _ hnorm_c).const_smul _).const_smul _).const_smul _
  have hdom : ∀ (n K : ℕ), ‖cauchyPowerSeries (f K) 0 R n (fun _ => z)‖ ≤ M * (1 / 2 : ℝ) ^ n := by
    intro n K
    have h1 := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries (f K) 0 R n) (fun _ => z)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := norm_cauchyPowerSeries_le (f K) 0 R n
    have hint_le : ∫ θ : ℝ in 0..2 * Real.pi, ‖f K (circleMap 0 R θ)‖ ≤ (2 * Real.pi) * M := by
      have hle : ∫ θ : ℝ in 0..2 * Real.pi, ‖f K (circleMap 0 R θ)‖ ≤
          ∫ _θ : ℝ in 0..2 * Real.pi, M :=
        intervalIntegral.integral_mono_on (by positivity)
          (((hdiff K).continuous.comp (continuous_circleMap 0 R)).norm.intervalIntegrable _ _)
          intervalIntegrable_const fun θ _ => hM K _ (by simpa [norm_circleMap_zero] using abs_of_pos hR_pos)
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
    have hnorm_p : ‖cauchyPowerSeries (f K) 0 R n‖ ≤ M * R⁻¹ ^ n := by
      refine h2.trans ?_
      rw [abs_of_pos hR_pos]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f K (circleMap 0 R θ)‖
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * M) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = M := by field_simp [Real.pi_ne_zero]
    have hzR : ‖z‖ / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [R]; linarith
    calc ‖cauchyPowerSeries (f K) 0 R n (fun _ => z)‖
        ≤ (M * R⁻¹ ^ n) * ‖z‖ ^ n := h1.trans (mul_le_mul_of_nonneg_right hnorm_p (by positivity))
      _ = M * (‖z‖ / R) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ M * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzR n) hM_nn
  simp_rw [hval_tsum]
  rw [h1_tsum]
  exact tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M)
    hterm_lim (Eventually.of_forall fun K n => hdom n K)

/-! ### 2. All-Coupling Convergence of `carlemanDet4 z (chiralTMat K Ahat)` -/

/-- **All-Coupling Convergence of the 4-Regularized Carleman Determinant (`∀ z ∈ ℂ`):**
for any finite-mode gauge field `Ahat` supported on `box2D R` with zero harmonic mode (`Â_μ(0) = 0`),
`carlemanDet4 z (chiralTMat K Ahat) → 1` as `K → ∞` for EVERY `z ∈ ℂ`. -/
theorem tendsto_carlemanDet4_chiralTMat_one (R : ℕ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (h0 : ∀ μ, Ahat μ (0, 0) = 0) (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ∀ z : ℂ, Tendsto (fun K : ℕ => carlemanDet4 z (chiralTMat K Ahat)) atTop (nhds 1) := by
  let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
  let B : ℝ := CA / Real.pi
  have hB_nn : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) Real.pi_pos.le
  have hrow_bd : ∀ (K : ℕ) (k : box2D K), ∑ l : box2D K, ‖chiralTMat K Ahat k l‖ ≤ B := fun K k => by
    calc ∑ l : box2D K, ‖chiralTMat K Ahat k l‖
        = ∑ l : box2D K, ‖chiralAPlus Ahat (k.1 - l.1)‖ / ‖pC k.1‖ :=
          Finset.sum_congr rfl fun l _ => by change ‖chiralAPlus Ahat (k.1 - l.1) / pC k.1‖ = _; rw [norm_div]
      _ ≤ ∑ l : box2D K, ‖chiralAPlus Ahat (k.1 - l.1)‖ / Real.pi :=
          Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos (pi_le_norm_pC k.1)
      _ = (∑ l : box2D K, ‖chiralAPlus Ahat (k.1 - l.1)‖) / Real.pi := (Finset.sum_div _ _ _).symm
      _ ≤ CA / Real.pi := div_le_div_of_nonneg_right (sum_chiralAPlus_row_le hsupp k.1) Real.pi_pos.le
  let M4 : ℝ := (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 4) * CA ^ 4
  let r₀ : ℝ := (2 * B + 1)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (by linarith)
  refine tendsto_entire_of_circle_and_bound (fun K z => carlemanDet4 z (chiralTMat K Ahat))
    (fun K => differentiable_carlemanDet4 (chiralTMat K Ahat))
    (fun rad _ => ⟨Real.exp (24 * rad ^ 4 * M4), (Real.exp_pos _).le, fun K w hw => by
      refine (norm_carlemanDet4_le w (chiralTMat K Ahat)).trans ?_
      rw [hw]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsNormSq_chiralTMat_sq_le K R hsupp) (by positivity))⟩)
    hr₀_pos ?_
  intro w hw
  have hwr : ‖w‖ * B ≤ 1 / 2 := by
    rw [hw]; dsimp only [r₀]
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < 2 * B + 1)]
    linarith
  have hwB : ‖w‖ * B < 1 := lt_of_le_of_lt hwr (by norm_num)
  simp_rw [carlemanDet4_eq_exp_tsum (chiralTMat _ Ahat) (hrow_bd _) hwB]
  rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm]
  refine (Complex.continuous_exp.tendsto 0).comp ?_
  let S3 : ℝ := ∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 3
  have hdom_sum : Summable (fun n : ℕ => (S3 * Real.pi ^ 3) * (1 / 2 : ℝ) ^ (n + 4)) := by
    have h1 := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      ((S3 * Real.pi ^ 3) * (1 / 2 : ℝ) ^ 4)
    exact h1.congr fun n => by rw [pow_add]; ring
  have hterm_lim : ∀ n : ℕ,
      Tendsto (fun K : ℕ => ((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) *
        w ^ (n + 4) * Matrix.trace (chiralTMat K Ahat ^ (n + 4))) atTop (nhds 0) := fun n => by
    have htr := tendsto_chiralTMat_trace_pow_zero (n := n + 4) (by omega) R h0 hsupp
    simpa using htr.const_mul (((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) * w ^ (n + 4))
  have hterm_bd : ∀ (K n : ℕ),
      ‖((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) * w ^ (n + 4) *
        Matrix.trace (chiralTMat K Ahat ^ (n + 4))‖ ≤
      (S3 * Real.pi ^ 3) * (1 / 2 : ℝ) ^ (n + 4) := fun K n => by
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      norm_pow]
    have htr_le := norm_trace_chiralTMat_pow_le (n := n + 4) (by omega) K R hsupp
    have hdiv1 : (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n + 4 by omega)) (by positivity)
    have hS3_nn : 0 ≤ S3 := tsum_nonneg fun _ => by positivity
    calc (1 / ((n + 4 : ℕ) : ℝ)) * ‖w‖ ^ (n + 4) * ‖Matrix.trace (chiralTMat K Ahat ^ (n + 4))‖
        ≤ 1 * ‖w‖ ^ (n + 4) * (S3 * Real.pi ^ 3 * B ^ (n + 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdiv1 (by positivity)) htr_le (norm_nonneg _) (by positivity)
      _ = (S3 * Real.pi ^ 3) * (‖w‖ * B) ^ (n + 4) := by rw [mul_pow]; ring
      _ ≤ (S3 * Real.pi ^ 3) * (1 / 2 : ℝ) ^ (n + 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwr (n + 4)) (by positivity)
  simpa using tendsto_tsum_of_dominated_convergence hdom_sum hterm_lim
    (Eventually.of_forall fun K n => hterm_bd K n)

/-! ### 3. Exact Non-Perturbative All-Orders Regulated Fermion Determinant on `T²` -/

private lemma det_one_add_diracPropPert (K : ℕ) (e : ℝ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    (1 + freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat).det =
      (1 + (-(e : ℂ)) • chiralTMat K Ahat).det *
        conj ((1 + (-(e : ℂ)) • chiralTMat K Ahat).det) := by
  let T := freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat
  let eC := chiralIdxEquiv (box2D K)
  have h1T_re : Matrix.reindex eC eC (1 + T) =
      Matrix.fromBlocks (1 + (-(e : ℂ)) • chiralTMat K Ahat) 0 0
        (1 + (-(e : ℂ)) • chiralTMatMinus K Ahat) := by
    have h1 : Matrix.reindex eC eC (1 + T) = 1 + Matrix.reindex eC eC T := by
      ext s t; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [h1, diracPropPert_reindex_chiral K e Ahat]
    ext s t; cases s <;> cases t <;> simp [Matrix.one_apply]
  have hdet_minus : (1 + (-(e : ℂ)) • chiralTMatMinus K Ahat).det =
      conj ((1 + (-(e : ℂ)) • chiralTMat K Ahat).det) := by
    let D := Matrix.diagonal (fun k : box2D K => conj (pC k.1))
    let Dinv := Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹)
    have hDD : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext k l; by_cases h : k = l
      · subst h; simp [inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (pC_ne_zero k.1))]
      · simp [h]
    have hsim : 1 + (-(e : ℂ)) • chiralTMatMinus K Ahat =
        Dinv * (1 + (-(e : ℂ)) • chiralTMat K Ahat)ᴴ * D := by
      rw [chiralTMatMinus_eq_conj_sim K hreal, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_ofReal,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hDD, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsim, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDD, Matrix.det_one,
      one_mul, Matrix.det_conjTranspose]; rfl
  rw [← Matrix.det_reindex_self eC (1 + T), h1T_re, Matrix.det_fromBlocks_zero₁₂, hdet_minus]

/-- Exact finite-mode determinant factorization relating `det(D_K(A)) / det(D_K(0))` to
`carlemanDet4 (-e) (chiralTMat K Ahat)`, `renormalizedOneLoopLogDet`, and `Tr(T_K^3)`. -/
private lemma det_ratio_eq_carleman_mul_exp (K : ℕ) (e : ℝ) (F : Finset (ℤ × ℤ))
    {Ahat : Fin 2 → (ℤ × ℤ) → ℂ} (h0 : ∀ μ, Ahat μ (0, 0) = 0)
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    ((diracModeMat (box2D K) antiperiodicTwist e Ahat).det /
      (diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)).det) *
      Complex.exp (-(((e ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ)) =
    (carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat) *
      conj (carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat))) *
    Complex.exp (renormalizedOneLoopLogDet K e F Ahat +
      (1 / 3 : ℂ) * Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ 3)) := by
  let D0 := diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)
  let DA := diracModeMat (box2D K) antiperiodicTwist e Ahat
  let T := freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat
  have hD0_inv : D0 * freeDiracPropMat (box2D K) antiperiodicTwist = 1 :=
    freeDiracModeMat_mul_prop (box2D K) antiperiodicTwist e fun k _ => (normSq2D_antiperiodic_pos k).ne'
  have hD0_det_ne : D0.det ≠ 0 := by
    intro hzero
    have := congrArg Matrix.det hD0_inv
    rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hDA_fac : DA = D0 * (1 + T) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hD0_inv, Matrix.one_mul]
    simp [DA, D0, gaugePertMat]
  have hdet_ratio : DA.det / D0.det = (1 + T).det := by
    rw [hDA_fac, Matrix.det_mul, mul_div_cancel_left₀ _ hD0_det_ne]
  have hdet_1T := det_one_add_diracPropPert K e hreal
  -- Expand carlemanDet4 * conj(carlemanDet4)
  have htr1 : Matrix.trace (chiralTMat K Ahat) = 0 := by
    unfold Matrix.trace
    refine Finset.sum_eq_zero fun k _ => ?_
    change chiralAPlus Ahat (k.1 - k.1) / pC k.1 = 0
    have hz : k.1 - k.1 = (0, 0) := sub_self k.1
    rw [hz]; simp [chiralAPlus, h0 0, h0 1]
  have hcarl_prod :
      carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat) *
        conj (carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat)) =
      (1 + T).det *
        Complex.exp ((1 / 2 : ℂ) * Matrix.trace (T ^ 2) - (1 / 3 : ℂ) * Matrix.trace (T ^ 3)) := by
    unfold carlemanDet4
    rw [htr1, mul_zero, zero_add, map_mul, ← Complex.exp_conj, hdet_1T]
    have hexp_comb :
        Complex.exp ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
            (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3)) *
        Complex.exp (conj ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
            (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3))) =
        Complex.exp ((1 / 2 : ℂ) * Matrix.trace (T ^ 2) - (1 / 3 : ℂ) * Matrix.trace (T ^ 3)) := by
      rw [← Complex.exp_add]
      congr 1
      have htr2 := trace_diracPropPert_pow K 2 e hreal
      have htr3 := trace_diracPropPert_pow K 3 e hreal
      change _ = (1 / 2 : ℂ) * Matrix.trace (T ^ 2) - (1 / 3 : ℂ) * Matrix.trace (T ^ 3)
      rw [htr2, htr3]
      simp only [map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat, Complex.conj_ofReal]
      have hre2 : Matrix.trace (chiralTMat K Ahat ^ 2) + conj (Matrix.trace (chiralTMat K Ahat ^ 2)) =
          2 * ((Matrix.trace (chiralTMat K Ahat ^ 2)).re : ℂ) := by
        rw [Complex.add_conj]; push_cast; rfl
      have hre3 : Matrix.trace (chiralTMat K Ahat ^ 3) + conj (Matrix.trace (chiralTMat K Ahat ^ 3)) =
          2 * ((Matrix.trace (chiralTMat K Ahat ^ 3)).re : ℂ) := by
        rw [Complex.add_conj]; push_cast; rfl
      linear_combination ((e : ℂ) ^ 2 / 2) * hre2 + ((e : ℂ) ^ 3 / 3) * hre3
    calc ((1 + (-(e : ℂ)) • chiralTMat K Ahat).det *
            Complex.exp ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
              (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3))) *
          (conj (1 + (-(e : ℂ)) • chiralTMat K Ahat).det *
            Complex.exp (conj ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
              (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3))))
        = ((1 + (-(e : ℂ)) • chiralTMat K Ahat).det * conj (1 + (-(e : ℂ)) • chiralTMat K Ahat).det) *
          (Complex.exp ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
              (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3)) *
            Complex.exp (conj ((-(e : ℂ)) ^ 2 / 2 * Matrix.trace (chiralTMat K Ahat ^ 2) -
              (-(e : ℂ)) ^ 3 / 3 * Matrix.trace (chiralTMat K Ahat ^ 3)))) := by ring
      _ = _ := by rw [hexp_comb]
  rw [hdet_ratio, hcarl_prod, mul_assoc, ← Complex.exp_add]
  congr 1; unfold renormalizedOneLoopLogDet; congr 1; ring

/-- **Exact Non-Perturbative All-Orders Regulated Fermion Determinant on `T²` (ALL `e ∈ ℝ`):**
for EVERY coupling `e : ℝ`, EVERY finite mode set `F ⊆ ℤ² \ {(0, 0)}`, and EVERY real Hodge
gauge potential `A = dχ + *dφ` supported on `F`, the counterterm-renormalized exact finite-mode
Dirac determinant ratio converges as `K → ∞` to `exp(-(e² / (2π)) ∑_{m ∈ F} ‖qC m‖² ‖φ̂_m‖²)`,
exact to all orders in `e A` and manifestly independent of the pure-gauge potential `χ`. -/
theorem tendsto_exactRegDiracDet_hodge (e : ℝ) (F : Finset (ℤ × ℤ)) (hF0 : (0, 0) ∉ F)
    (χhat φhat : (ℤ × ℤ) → ℂ)
    (hχ_supp : ∀ m ∉ F, χhat m = 0) (hφ_supp : ∀ m ∉ F, φhat m = 0)
    (hχ_real : ∀ m, conj (χhat m) = χhat (-m)) (hφ_real : ∀ m, conj (φhat m) = φhat (-m)) :
    Tendsto (fun K : ℕ =>
      ((diracModeMat (box2D K) antiperiodicTwist e (hodgeFourierGauge χhat φhat)).det /
        (diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)).det) *
      Complex.exp (-(((e ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖hodgeFourierGauge χhat φhat 0 m‖ ^ 2 +
          ‖hodgeFourierGauge χhat φhat 1 m‖ ^ 2) : ℝ) : ℂ)))
      atTop
      (nhds (Complex.exp (((-(e ^ 2 / (2 * Real.pi)) *
        ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)))) := by
  let Ahat := hodgeFourierGauge χhat φhat
  let R : ℕ := F.sup fun m => max m.1.natAbs m.2.natAbs
  have hFsub : ∀ m ∈ F, m ∈ box2D R := fun m hm => by
    have hle : max m.1.natAbs m.2.natAbs ≤ R :=
      Finset.le_sup (f := fun m : ℤ × ℤ => max m.1.natAbs m.2.natAbs) hm
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]; omega
  have hA_supp : ∀ μ m, m ∉ F → Ahat μ m = 0 := fun μ m hm => by
    fin_cases μ <;> simp [Ahat, hodgeFourierGauge, hχ_supp m hm, hφ_supp m hm]
  have hA_suppR : ∀ μ m, m ∉ box2D R → Ahat μ m = 0 := fun μ m hm =>
    hA_supp μ m fun h => hm (hFsub m h)
  have hA_0 : ∀ μ, Ahat μ (0, 0) = 0 := fun μ => hA_supp μ (0, 0) hF0
  have hA_real : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m) := fun μ m => by
    fin_cases μ <;>
      simp only [Ahat, hodgeFourierGauge, map_add, map_sub, map_mul, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, hχ_real, hφ_real, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
        Complex.ofReal_neg] <;> ring
  have hrew : ∀ K : ℕ,
      ((diracModeMat (box2D K) antiperiodicTwist e Ahat).det /
        (diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)).det) *
      Complex.exp (-(((e ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ)) =
      carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat) *
      conj (carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat)) *
      Complex.exp (renormalizedOneLoopLogDet K e F Ahat +
        (1 / 3 : ℂ) * Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ 3)) :=
    fun K => det_ratio_eq_carleman_mul_exp K e F hA_0 hA_real
  simp_rw [show hodgeFourierGauge χhat φhat = Ahat from rfl, hrew]
  have hcarl := tendsto_carlemanDet4_chiralTMat_one R hA_0 hA_suppR (-(e : ℂ))
  have hcarl_conj : Tendsto (fun K : ℕ => conj (carlemanDet4 (-(e : ℂ)) (chiralTMat K Ahat)))
      atTop (nhds 1) := by
    have h1 := (Complex.continuous_conj.tendsto 1).comp hcarl
    simpa [Function.comp_def] using h1
  have h1loop := tendsto_renormalizedOneLoopLogDet_hodge e F hF0 χhat φhat hχ_supp hφ_supp hχ_real hφ_real
  have htr3 := tendsto_diracPropPert_trace_pow_zero (n := 3) le_rfl e F hF0 hA_supp hA_real
  have hexp_lim : Tendsto (fun K : ℕ =>
      Complex.exp (renormalizedOneLoopLogDet K e F Ahat +
        (1 / 3 : ℂ) * Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ 3)))
      atTop
      (nhds (Complex.exp (((-(e ^ 2 / (2 * Real.pi)) *
        ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)))) := by
    have hsum := h1loop.add (htr3.const_mul (1 / 3 : ℂ))
    simp only [mul_zero, add_zero] at hsum
    exact (Complex.continuous_exp.tendsto _).comp hsum
  have hprod := (hcarl.mul hcarl_conj).mul hexp_lim
  simpa only [one_mul] using hprod

/-- **Exact All-Orders Matthews–Salam Berezin Path-Integral Determinant Theorem on `T²`:**
identifies the UV-regulated finite-mode Grassmann integral ratio
`(∫ exp(ψ̄ D_K(A) ψ) / ∫ exp(ψ̄ D_K(0) ψ)) * exp(-(e²/(4π)) ∫ |A|²)` with
`exp(-(e²/(2π)) ∑_{m ∈ F} ‖qC m‖² ‖φ̂_m‖²)` in the continuum limit `K → ∞`, for every `e : ℝ`. -/
theorem tendsto_exactRegBerezinDet_hodge (e : ℝ) (F : Finset (ℤ × ℤ)) (hF0 : (0, 0) ∉ F)
    (χhat φhat : (ℤ × ℤ) → ℂ)
    (hχ_supp : ∀ m ∉ F, χhat m = 0) (hφ_supp : ∀ m ∉ F, φhat m = 0)
    (hχ_real : ∀ m, conj (χhat m) = χhat (-m)) (hφ_real : ∀ m, conj (φhat m) = φhat (-m)) :
    Tendsto (fun K : ℕ =>
      (berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e (hodgeFourierGauge χhat φhat)))) /
        berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e (fun _ _ => 0))))) *
      Complex.exp (-(((e ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖hodgeFourierGauge χhat φhat 0 m‖ ^ 2 +
          ‖hodgeFourierGauge χhat φhat 1 m‖ ^ 2) : ℝ) : ℂ)))
      atTop
      (nhds (Complex.exp (((-(e ^ 2 / (2 * Real.pi)) *
        ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)))) := by
  have hA_real : ∀ μ m, conj (hodgeFourierGauge χhat φhat μ m) = hodgeFourierGauge χhat φhat μ (-m) :=
    fun μ m => by
      fin_cases μ <;>
        simp only [hodgeFourierGauge, map_add, map_sub, map_mul, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal, hχ_real, hφ_real, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
          Complex.ofReal_neg] <;> ring
  have h0_real : ∀ μ m, conj ((fun (_ : Fin 2) (_ : ℤ × ℤ) => (0 : ℂ)) μ m) = 0 := fun _ _ => by simp
  have hrew : ∀ K : ℕ,
      berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e (hodgeFourierGauge χhat φhat)))) /
        berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e (fun _ _ => 0)))) =
      (diracModeMat (box2D K) antiperiodicTwist e (hodgeFourierGauge χhat φhat)).det /
        (diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)).det := fun K => by
    rw [(schwinger_berezin_matthews_salam (box2D K) antiperiodicTwist e _ hA_real).1,
      (schwinger_berezin_matthews_salam (box2D K) antiperiodicTwist e _ h0_real).1]
  simp_rw [hrew]
  exact tendsto_exactRegDiracDet_hodge e F hF0 χhat φhat hχ_supp hφ_supp hχ_real hφ_real

/-- Concrete non-vacuity sanity check at STRONG coupling `e = 10` (far beyond `|e| C_A < π`!):
for the single-mode real Hodge gauge field `χ = 0`, `φ(x) = 2 cos(2π x₁)`, verifies exact all-orders
convergence of the counterterm-renormalized Berezin determinant ratio to `exp(-400 π)`. -/
theorem schwinger_exactDet_nonvacuity_check :
    let F : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)}
    let φhat : (ℤ × ℤ) → ℂ := fun m => if m ∈ F then 1 else 0
    Tendsto (fun K : ℕ =>
      (berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist 10 (hodgeFourierGauge (fun _ => 0) φhat)))) /
        berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist 10 (fun _ _ => 0))))) *
      Complex.exp (-((((10 : ℝ) ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖hodgeFourierGauge (fun _ => 0) φhat 0 m‖ ^ 2 +
          ‖hodgeFourierGauge (fun _ => 0) φhat 1 m‖ ^ 2) : ℝ) : ℂ)))
      atTop
      (nhds (Complex.exp (((-((10 : ℝ) ^ 2 / (2 * Real.pi)) *
        ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)))) := by
  intro F φhat
  have hF0 : (0, 0) ∉ F := by decide
  have hφ_supp : ∀ m ∉ F, φhat m = 0 := fun m hm => by simp only [φhat, if_neg hm]
  have hφ_real : ∀ m, conj (φhat m) = φhat (-m) := fun m => by
    simp only [φhat, F, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = (1, 0)
    · subst h1; simp
    · by_cases h2 : m = (-1, 0)
      · subst h2; simp
      · have h3 : -m ≠ (1, 0) := fun h => h2 (by rw [← neg_neg m, h]; rfl)
        have h4 : -m ≠ (-1, 0) := fun h => h1 (by rw [← neg_neg m, h]; rfl)
        simp [h1, h2, h3, h4]
  exact tendsto_exactRegBerezinDet_hodge 10 F hF0 (fun _ => 0) φhat
    (fun _ _ => rfl) hφ_supp (fun _ => by simp) hφ_real

end

end SymmetryPhysics.QFT2D.Schwinger2D
