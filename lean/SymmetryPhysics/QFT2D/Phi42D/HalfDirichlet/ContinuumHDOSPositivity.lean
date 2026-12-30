/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSBase

/-!
# Strict 2-Point Positivity, Free-Field Gaussian Baseline, and Non-Gaussianity Bridge

Establishes core non-triviality and Gaussian-comparison results for the continuum Half-Dirichlet
`φ⁴₂` Schwinger functions `dirHDSchwinger` and `dirHDInfSchwinger`:

1. **Strict 2-Point Positivity (`dirHDSchwinger2_pos_of_nonneg`,
   `dirHDInfSchwinger2_pos_of_nonneg`):**
   proves unconditional finite-volume positivity `0 < dirHDSchwinger ... 0 (0, 0) L hL 2 ![f, f]`
   whenever `f ≥ 0` is positive at some point of `dirSquare 0 (0, 0) L` (using the strictly
   positive fundamental Dirichlet sine mode `sin2D (1, 1) > 0` on `(0, 1)²`), and lifts this
   under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam` to strict infinite-volume positivity
   `0 < dirHDInfSchwinger m hm lam hlam 2 ![f, f]` for EVERY nonzero nonnegative `f : TestFnR2`.
2. **Exact Free-Field (`lam = 0`) Gaussian Baseline (`dirHDSchwinger_free_u4_eq_zero`,
   `dirHDInfSchwinger_free_u4_eq_zero`):**
   proves exact Gaussian Wick vanishing `S₄(f, f, f, f) - 3 S₂(f, f)² = 0` at `lam = 0` for every
   `f : TestFnR2` via `gff_stein_prod_wickPoly` and first-chaos hypercontractivity.
3. **Non-Gaussianity Exclusion Bridge (`dirHDInf_not_gaussian_of_u4_neg`):**
   any strict connected 4-point witness `U₄(h, h, h, h) < 0` on `dirHDInfSchwinger` rules out
   every Gaussian field of any covariance `G : TestFnR2 → TestFnR2 → ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Strict 2-Point Positivity (`0 < S₂(f, f)`) -/

private lemma sin2D_one_one_nonneg {y : ℝ × ℝ} (hy : y ∈ unitSquare) : 0 ≤ sin2D (1, 1) y := by
  unfold sin2D sin1D; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
  have h1 : 0 ≤ Real.sin (Real.pi * y.1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hy.1.1) (by nlinarith [Real.pi_pos, hy.1.2])
  have h2 : 0 ≤ Real.sin (Real.pi * y.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hy.2.1) (by nlinarith [Real.pi_pos, hy.2.2])
  positivity

private lemma sin2D_one_one_pos {y : ℝ × ℝ} (hy : y ∈ unitOpenSquare) : 0 < sin2D (1, 1) y := by
  unfold sin2D sin1D; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
  have h1 : 0 < Real.sin (Real.pi * y.1) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1.1) (by nlinarith [Real.pi_pos, hy.1.2])
  have h2 : 0 < Real.sin (Real.pi * y.2) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.2.1) (by nlinarith [Real.pi_pos, hy.2.2])
  positivity

private lemma integral_dirWick_one_sq_eq (m : ℝ) (hm : 0 < m) (K : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume) :
    ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) =
      ∑ k ∈ posBox2D K, 4 * (gffEig (2 * m) k)⁻¹ *
        (∫ x in unitSquare, sin2D (k.1.toNat, k.2.toNat) x * g x) ^ 2 := by
  have hmul := integral_dirWick_mul_eq m hm (le_refl K) 1 hg_meas hg_int
  simp_rw [← sq, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hmul
  rw [hmul]
  have hi_k : ∀ k ∈ posBox2D K, IntegrableOn (fun x => sin2D (k.1.toNat, k.2.toNat) x * g x) unitSquare volume :=
    fun k _ => (hg_int.norm.const_mul 2).mono' ((continuous_sin2D _).measurable.mul hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_sin2D_le _ x) (abs_nonneg _))
  have hexp : ∀ x : ℝ × ℝ, ∫ y in unitSquare, dirCov m K x y * (g x * g y) =
      ∑ k ∈ posBox2D K, 4 * (gffEig (2 * m) k)⁻¹ * (sin2D (k.1.toNat, k.2.toNat) x * g x) *
        (∫ y in unitSquare, sin2D (k.1.toNat, k.2.toNat) y * g y) := fun x => by
    have hpt : (fun y => dirCov m K x y * (g x * g y)) = fun y =>
        ∑ k ∈ posBox2D K, (4 * (gffEig (2 * m) k)⁻¹ * (sin2D (k.1.toNat, k.2.toNat) x * g x)) *
          (sin2D (k.1.toNat, k.2.toNat) y * g y) := funext fun y => by
      unfold dirCov; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpt, integral_finsetSum (posBox2D K) fun k hk => (hi_k k hk).const_mul _]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  simp_rw [hexp]
  rw [integral_finsetSum (posBox2D K) fun k hk => ((hi_k k hk).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul, sq]; ring

/-- **Unconditional Finite-Volume Strict 2-Point Positivity:**
for every `m > 0`, `lam ≥ 0`, `L > 0`, and nonnegative `f : TestFnR2` strictly positive at some
`x₀ ∈ dirSquare 0 (0, 0) L`, `0 < dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![f, f]`. -/
theorem dirHDSchwinger2_pos_of_nonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (L : ℝ) (hL : 0 < L) {f : TestFnR2} (hf_nn : ∀ x, 0 ≤ f.toFun x)
    {x₀ : ℝ × ℝ} (hx₀_mem : x₀ ∈ dirSquare 0 (0, 0) L) (hx₀_pos : 0 < f.toFun x₀) :
    0 < dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![f, f] := by
  have hLm : 0 < L * m := mul_pos hL hm
  have h2Lm : 0 < 2 * (L * m) := by positivity
  let μ := gffMeasure (2 * (L * m)) h2Lm
  let g := dirPullback 0 (0, 0) L f
  have hg_m := measurable_dirPullback 0 (0, 0) L f
  have hg_i := (integrableOn_dirPullback 0 (0, 0) L f).1
  have hg_s := (integrableOn_dirPullback 0 (0, 0) L f).2
  have hg_c := continuous_dirPullback 0 (0, 0) L f
  let y₀ : ℝ × ℝ := dirSquareToUnit 0 (0, 0) L x₀
  have hy₀_open : y₀ ∈ unitOpenSquare := dirSquareToUnit_mem_unitOpenSquare hL hx₀_mem
  have hy₀_g : 0 < g y₀ := by
    dsimp only [g, dirPullback, y₀]; rw [unitToDirSquare_dirSquareToUnit 0 (0, 0) hL.ne']; exact hx₀_pos
  have hc11_pos : 0 < ∫ y in unitSquare, sin2D (1, 1) y * g y := by
    have hint : IntegrableOn (fun y => sin2D (1, 1) y * g y) unitSquare volume :=
      ((continuous_sin2D (1, 1)).mul hg_c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hae_nn : ∀ᵐ y ∂volume.restrict unitSquare, 0 ≤ sin2D (1, 1) y * g y :=
      (ae_restrict_mem measurableSet_unitSquare).mono fun y hy => mul_nonneg (sin2D_one_one_nonneg hy) (hf_nn _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nn hint]
    have hopen : IsOpen (Function.support (fun y => sin2D (1, 1) y * g y) ∩ unitOpenSquare) :=
      (((continuous_sin2D (1, 1)).mul hg_c).isOpen_support).inter (isOpen_Ioo.prod isOpen_Ioo)
    have hsub : Function.support (fun y => sin2D (1, 1) y * g y) ∩ unitOpenSquare ⊆
        Function.support (fun y => sin2D (1, 1) y * g y) ∩ unitSquare := fun y ⟨h1, h2⟩ =>
      ⟨h1, ⟨⟨h2.1.1.le, h2.1.2.le⟩, ⟨h2.2.1.le, h2.2.2.le⟩⟩⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨y₀, (mul_pos (sin2D_one_one_pos hy₀_open) hy₀_g).ne', hy₀_open⟩)
      (measure_mono hsub)
  let c₀ : ℝ := 4 * (gffEig (2 * (L * m)) (1, 1))⁻¹ * (∫ y in unitSquare, sin2D (1, 1) y * g y) ^ 2
  have hc0_pos : 0 < c₀ := mul_pos (mul_pos (by norm_num) (inv_pos.mpr (gffEig_pos h2Lm (1, 1)))) (sq_pos_of_pos hc11_pos)
  have hK_ge : ∀ K : ℕ, 1 ≤ K → c₀ ≤ ‖dirWickLp (L * m) hLm K 1 hg_i‖ ^ 2 := fun K hK => by
    have hnorm : ‖dirWickLp (L * m) hLm K 1 hg_i‖ ^ 2 = ∫ ω, (dirWick (L * m) K 1 g ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 hg_i 2 (by simp))).mono fun ω hω => ?_)
      dsimp only [dirWickLp]; rw [hω, RCLike.inner_apply, conj_trivial, sq]
    rw [hnorm, integral_dirWick_one_sq_eq (L * m) hLm K hg_m hg_i]
    have hmem : ((1 : ℤ), (1 : ℤ)) ∈ posBox2D K := by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc]; omega
    exact Finset.single_le_sum (f := fun k : ℤ × ℤ => 4 * (gffEig (2 * (L * m)) k)⁻¹ *
        (∫ x in unitSquare, sin2D (k.1.toNat, k.2.toNat) x * g x) ^ 2)
      (fun k _ => mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2Lm k).le)) (sq_nonneg _)) hmem
  have hlim_sq : 0 < ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_s ω) ^ 2 ∂μ := by
    have hnorm_lim : Tendsto (fun K : ℕ => ‖dirWickLp (L * m) hLm K 1 hg_i‖ ^ 2) atTop
        (𝓝 (‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2)) :=
      ((tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s).norm).pow 2
    have hge : c₀ ≤ ‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 :=
      ge_of_tendsto hnorm_lim ((eventually_ge_atTop 1).mono hK_ge)
    have heq : ‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 =
        ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_s ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s).mono fun ω hω => ?_)
      dsimp only; unfold phiDirUnit; rw [hω, RCLike.inner_apply, conj_trivial, sq]
    linarith
  have hrew2 : dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![f, f] =
      (dirHDPartition m hm L hL lam)⁻¹ *
        ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
          (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2 ∂μ := by
    unfold dirHDSchwinger; rw [integral_dirHDMeasure_eq m hm L hL hlam]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_two, sq]
  rw [hrew2]
  refine mul_pos (inv_pos.mpr (dirHDPartition_pos m hm L hL hlam)) ?_
  have hint_w : Integrable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
      (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2) μ := by
    have hE2 : MemLp (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) 2 μ := by
      have hm_e : Measurable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))
      refine (memLp_two_iff_integrable_sq hm_e.aestronglyMeasurable).mpr ?_
      exact (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ 2 * (L ^ 2 * lam))).1.congr
        (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    have hP2 : MemLp (fun ω => (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2) 2 μ :=
      memLp_pow_of_memLp_all (fun q hq => (memLp_phiDirUnit_all (L * m) hLm hg_m hg_i hg_s q hq).const_mul (L ^ 2)) 2 2 (by simp)
    exact hE2.integrable_mul hP2
  have hnn_w : 0 ≤ fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
      (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2 := fun ω => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hge0 : 0 ≤ ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
      (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2 ∂μ := integral_nonneg hnn_w
  refine lt_of_le_of_ne hge0 (Ne.symm fun h0 => ?_)
  have hae0 := (integral_eq_zero_iff_of_nonneg hnn_w hint_w).mp h0
  have hphi_ae0 : (fun ω => (phiDirUnit (L * m) hLm hg_m hg_i hg_s ω) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) :=
    hae0.mono fun ω hω => by
      dsimp only [Pi.zero_apply] at hω ⊢
      have hsq0 : (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2 = 0 :=
        (mul_eq_zero.mp hω).resolve_left (Real.exp_pos _).ne'
      unfold phiDirSquare at hsq0; rw [mul_pow] at hsq0
      exact (mul_eq_zero.mp hsq0).resolve_left (by positivity)
  rw [integral_congr_ae hphi_ae0, integral_zero] at hlim_sq
  exact lt_irrefl 0 hlim_sq

/-- **Infinite-Volume Strict 2-Point Positivity (`0 < dirHDInfSchwinger ... 2 ![f, f]`):**
under `DirichletHDMonotoneAndBounded`, for EVERY nonzero nonnegative `f : TestFnR2`,
`0 < dirHDInfSchwinger m hm lam hlam 2 ![f, f]`. -/
theorem dirHDInfSchwinger2_pos_of_nonneg {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {f : TestFnR2}
    (hf_nn : ∀ x, 0 ≤ f.toFun x) (hf_ne : ∃ x, f.toFun x ≠ 0) :
    0 < dirHDInfSchwinger m hm lam hlam 2 ![f, f] := by
  obtain ⟨x₀, hx₀⟩ := hf_ne
  have hx₀_pos : 0 < f.toFun x₀ := lt_of_le_of_ne (hf_nn x₀) (Ne.symm hx₀)
  let L : ℝ := 2 * (max |x₀.1| |x₀.2| + 1)
  have hL : 0 < L := by dsimp only [L]; linarith [le_trans (abs_nonneg x₀.1) (le_max_left |x₀.1| |x₀.2|)]
  have hx₀_mem : x₀ ∈ dirSquare 0 (0, 0) L := by
    refine ⟨x₀, ?_, by simp [euclidIsom, rot2D_zero]⟩
    have h1 : |x₀.1| < L / 2 := by dsimp only [L]; linarith [le_max_left |x₀.1| |x₀.2|]
    have h2 : |x₀.2| < L / 2 := by dsimp only [L]; linarith [le_max_right |x₀.1| |x₀.2|]
    exact ⟨⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2⟩, ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2⟩⟩
  have hpos_L := dirHDSchwinger2_pos_of_nonneg m hm lam hlam L hL hf_nn hx₀_mem hx₀_pos
  have hf2_nn : ∀ (i : Fin 2) (x : ℝ × ℝ), 0 ≤ (![f, f] i).toFun x := fun i x => by fin_cases i <;> exact hf_nn x
  rw [dirHDInfSchwinger_eq_sSup_of_nonneg hMB ![f, f] hf2_nn]
  obtain ⟨M, hM⟩ := hMB.bdd_above_nonneg ![f, f] hf2_nn
  have hbdd : BddAbove {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsDirSquare Ω ∧ y = dirHDSchwingerSet m hm lam hlam Ω 2 ![f, f]} :=
    ⟨M, fun _ ⟨Ω, hΩ, hy⟩ => hy ▸ hM Ω hΩ⟩
  have hle : dirHDSchwinger m hm lam hlam 0 (0, 0) L hL 2 ![f, f] ≤
      dirHDInfSchwingerNonneg m hm lam hlam 2 ![f, f] := by
    rw [← dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) L hL]
    exact le_csSup hbdd ⟨dirSquare 0 (0, 0) L, ⟨0, (0, 0), L, hL, rfl⟩, rfl⟩
  exact hpos_L.trans_le hle

/-! ### 2. Exact Free-Field (`lam = 0`) Gaussian Baseline & Non-Gaussianity Exclusion Bridge -/

private lemma dirWick_one_gaussian_u4_zero (m : ℝ) (hm : 0 < m) (K : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g unitSquare volume) :
    let μ := gffMeasure (2 * m) (by positivity)
    ∫ ω, (dirWick m K 1 g ω) ^ 4 ∂μ - 3 * (∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ) ^ 2 = 0 := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let c : ℤ × ℤ → ℝ := fun k => if k ∈ posBox2D K then 2 * ∫ x in unitSquare, sin2D (k.1.toNat, k.2.toNat) x * g x else 0
  have hpos_sub : posBox2D K ⊆ box2D K := fun k hk => by
    simp only [posBox2D, box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
  have hlin : ∀ ω, dirWick m K 1 g ω = linMode (box2D K) c ω := fun ω => by
    unfold dirWick; simp_rw [wickPoly_one]; unfold phiDir linMode
    have hpt : (fun x => (∑ k ∈ posBox2D K, 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k) * g x) =
        fun x => ∑ k ∈ posBox2D K, (2 * ω k) * (sin2D (k.1.toNat, k.2.toNat) x * g x) :=
      funext fun x => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hi_k : ∀ k ∈ posBox2D K, IntegrableOn (fun x => sin2D (k.1.toNat, k.2.toNat) x * g x) unitSquare volume :=
      fun k _ => (hg_int.norm.const_mul 2).mono' ((continuous_sin2D _).measurable.aestronglyMeasurable.mul hg_int.1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_sin2D_le _ x) (abs_nonneg _))
    rw [hpt, integral_finsetSum (posBox2D K) fun k hk => (hi_k k hk).const_mul _]
    have hbox : ∑ k ∈ box2D K, c k * ω k = ∑ k ∈ posBox2D K, c k * ω k :=
      (Finset.sum_subset hpos_sub fun k _ hk => by simp [c, hk]).symm
    rw [hbox]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul]; simp only [c, hk, ↓reduceIte]; ring
  set σ2 : ℝ := gffModeVarBox (2 * m) K c
  have hW_zero : ∀ r : ℕ, ∫ ω, wickPoly (r + 1) σ2 (linMode (box2D K) c ω) ∂μ = 0 := fun r => by
    have hs := gff_stein_prod_wickPoly (2 * m) h2m K 1 (fun _ => c) (fun _ => 0) 0 r
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.prod_empty, mul_one,
      Finset.sum_empty] at hs
    exact hs
  have hlin_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (linMode (box2D K) c) q μ := fun q hq => by
    rw [show linMode (box2D K) c = dirWick m K 1 g from (funext hlin).symm]
    exact memLp_dirWick m hm K 1 hg_int q hq
  have h2_int : Integrable (fun ω => (linMode (box2D K) c ω) ^ 2) μ :=
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hlin_mem 2 1 (by simp))
  have h4_int : Integrable (fun ω => (linMode (box2D K) c ω) ^ 4) μ :=
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hlin_mem 4 1 (by simp))
  have hE2 : ∫ ω, (linMode (box2D K) c ω) ^ 2 ∂μ = σ2 := by
    have h1 : ∫ ω, wickPoly 2 σ2 (linMode (box2D K) c ω) ∂μ = 0 := hW_zero 1
    simp_rw [wickPoly_two] at h1
    rw [integral_sub h2_int (integrable_const σ2), integral_const, probReal_univ, one_smul] at h1; linarith
  have hE4 : ∫ ω, (linMode (box2D K) c ω) ^ 4 ∂μ = 3 * σ2 ^ 2 := by
    have h3 : ∫ ω, wickPoly 4 σ2 (linMode (box2D K) c ω) ∂μ = 0 := hW_zero 3
    simp_rw [wickPoly_four] at h3
    have h42_int : Integrable (fun ω => (linMode (box2D K) c ω) ^ 4 - 6 * σ2 * (linMode (box2D K) c ω) ^ 2) μ :=
      h4_int.sub (h2_int.const_mul (6 * σ2))
    rw [integral_add h42_int (integrable_const (3 * σ2 ^ 2)),
      integral_sub h4_int (h2_int.const_mul (6 * σ2)), integral_const_mul,
      integral_const, probReal_univ, one_smul, hE2] at h3; linarith
  simp_rw [hlin]; rw [hE4, hE2]; ring

/-- **Exact Free-Field (`lam = 0`) Gaussian Baseline on Every Square `dirSquare θ a L`:**
for every `m > 0`, `θ : ℝ`, `a : ℝ × ℝ`, `L > 0`, and `f : TestFnR2`, the free Dirichlet GFF
(`lam = 0`) satisfies `S₄(f, f, f, f) - 3 S₂(f, f)² = 0`. -/
theorem dirHDSchwinger_free_u4_eq_zero (m : ℝ) (hm : 0 < m)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    dirHDSchwinger m hm 0 le_rfl θ a L hL 4 ![f, f, f, f] -
      3 * (dirHDSchwinger m hm 0 le_rfl θ a L hL 2 ![f, f]) ^ 2 = 0 := by
  have hLm : 0 < L * m := mul_pos hL hm
  have h2Lm : 0 < 2 * (L * m) := by positivity
  let μ := gffMeasure (2 * (L * m)) h2Lm
  let g := dirPullback θ a L f
  have hg_m := measurable_dirPullback θ a L f
  have hg_i := (integrableOn_dirPullback θ a L f).1
  have hg_s := (integrableOn_dirPullback θ a L f).2
  have hZ0 : dirHDPartition m hm L hL 0 = 1 := by unfold dirHDPartition; simp [probReal_univ]
  have hS4 : dirHDSchwinger m hm 0 le_rfl θ a L hL 4 ![f, f, f, f] =
      L ^ 8 * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_s ω) ^ 4 ∂μ := by
    unfold dirHDSchwinger; rw [integral_dirHDMeasure_eq, hZ0, inv_one, one_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_four, phiDirSquare]; ring
  have hS2 : dirHDSchwinger m hm 0 le_rfl θ a L hL 2 ![f, f] =
      L ^ 4 * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_s ω) ^ 2 ∂μ := by
    unfold dirHDSchwinger; rw [integral_dirHDMeasure_eq, hZ0, inv_one, one_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_two, phiDirSquare]; ring
  let X : GFFSample → ℝ := phiDirUnit (L * m) hLm hg_m hg_i hg_s
  let XK : ℕ → GFFSample → ℝ := fun K => dirWick (L * m) K 1 g
  have hX_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp X q μ := memLp_phiDirUnit_all (L * m) hLm hg_m hg_i hg_s
  have hXK_mem : ∀ K, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (XK K) q μ := fun K => memLp_dirWick (L * m) hLm K 1 hg_i
  have hL2_lim : Tendsto (fun K : ℕ => ∫ ω, (XK K ω - X ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq : ∀ K : ℕ, ∫ ω, (XK K ω - X ω) ^ 2 ∂μ =
        ‖dirWickLp (L * m) hLm K 1 hg_i - dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 := fun K => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (dirWickLp (L * m) hLm K 1 hg_i) (dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s),
        MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 hg_i 2 (by simp)),
        dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s] with ω hsub h1 h2
      rw [hsub, Pi.sub_apply]; dsimp only [X, XK, phiDirUnit, dirWickLp]; rw [h1, h2, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [heq]
    simpa using ((tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s).sub
      (tendsto_const_nhds (x := dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s))).norm.pow 2
  have hX2_lim : Tendsto (fun K : ℕ => ∫ ω, (XK K ω) ^ 2 ∂μ) atTop (𝓝 (∫ ω, (X ω) ^ 2 ∂μ)) := by
    have hnorm : ∀ K : ℕ, ∫ ω, (XK K ω) ^ 2 ∂μ = ‖dirWickLp (L * m) hLm K 1 hg_i‖ ^ 2 := fun K => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 hg_i 2 (by simp))).mono fun ω hω => by
        dsimp only [XK, dirWickLp]; rw [hω, RCLike.inner_apply, conj_trivial, sq])
    have hnormX : ∫ ω, (X ω) ^ 2 ∂μ = ‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s).mono fun ω hω => by
        dsimp only [X, phiDirUnit]; rw [hω, RCLike.inner_apply, conj_trivial, sq])
    simp_rw [hnorm, hnormX]
    exact ((tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_s).norm).pow 2
  have hX4_lim : Tendsto (fun K : ℕ => ∫ ω, (XK K ω) ^ 4 ∂μ) atTop (𝓝 (∫ ω, (X ω) ^ 4 ∂μ)) := by
    have hX4_int : Integrable (fun ω => (X ω) ^ 4) μ := memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hX_mem 4 1 (by simp))
    have hX6_int : Integrable (fun ω => (X ω) ^ 6) μ := memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hX_mem 6 1 (by simp))
    have hdiff_bd : ∀ K : ℕ, |∫ ω, (XK K ω) ^ 4 ∂μ - ∫ ω, (X ω) ^ 4 ∂μ| ≤
        Real.sqrt (∫ ω, (XK K ω - X ω) ^ 2 ∂μ) *
          Real.sqrt (8 * ((5 * ∫ ω, (XK K ω) ^ 2 ∂μ) ^ 3 + ∫ ω, (X ω) ^ 6 ∂μ)) := fun K => by
      have hXK4_int : Integrable (fun ω => (XK K ω) ^ 4) μ :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (hXK_mem K) 4 1 (by simp))
      have hXK6_int : Integrable (fun ω => (XK K ω) ^ 6) μ :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (hXK_mem K) 6 1 (by simp))
      have hhc6 : ∫ ω, (XK K ω) ^ 6 ∂μ ≤ (5 * ∫ ω, (XK K ω) ^ 2 ∂μ) ^ 3 := by
        have h := gff_hypercontractivity_modePoly (2 * (L * m)) h2Lm (posBox2D K) 1 3 (by norm_num)
          (isModePoly_dirWick (L * m) K 1 hg_i)
        norm_num at h; exact h
      let A : GFFSample → ℝ := fun ω => XK K ω - X ω
      let B : GFFSample → ℝ := fun ω => (XK K ω) ^ 3 + (XK K ω) ^ 2 * X ω + XK K ω * (X ω) ^ 2 + (X ω) ^ 3
      have hA_lp : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp A q μ := fun q hq => (hXK_mem K q hq).sub (hX_mem q hq)
      have hB_lp : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp B q μ := fun q hq =>
        (((memLp_pow_of_memLp_all (hXK_mem K) 3 q hq).add
          (memLp_mul_of_all (memLp_pow_of_memLp_all (hXK_mem K) 2) hX_mem q hq)).add
          (memLp_mul_of_all (hXK_mem K) (memLp_pow_of_memLp_all hX_mem 2) q hq)).add
          (memLp_pow_of_memLp_all hX_mem 3 q hq)
      have hB_sq_le : ∀ ω, (B ω) ^ 2 ≤ 8 * ((XK K ω) ^ 6 + (X ω) ^ 6) := fun ω => by
        dsimp only [B]
        have h1 : |XK K ω ^ 3 + XK K ω ^ 2 * X ω + XK K ω * X ω ^ 2 + X ω ^ 3| ≤ 2 * (|XK K ω| ^ 3 + |X ω| ^ 3) := by
          have hab : |XK K ω| ^ 2 * |X ω| + |XK K ω| * |X ω| ^ 2 ≤ |XK K ω| ^ 3 + |X ω| ^ 3 := by
            nlinarith [sq_nonneg (|XK K ω| - |X ω|), abs_nonneg (XK K ω), abs_nonneg (X ω)]
          have h1a := abs_add_le (XK K ω ^ 3 + XK K ω ^ 2 * X ω + XK K ω * X ω ^ 2) (X ω ^ 3)
          have h1b := abs_add_le (XK K ω ^ 3 + XK K ω ^ 2 * X ω) (XK K ω * X ω ^ 2)
          have h1c := abs_add_le (XK K ω ^ 3) (XK K ω ^ 2 * X ω)
          simp only [abs_mul, abs_pow] at h1a h1b h1c
          linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at hsq
        have hpow6 : ∀ r : ℝ, (|r| ^ 3) ^ 2 = r ^ 6 := fun r => by rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
        nlinarith [hsq, sq_nonneg (|XK K ω| ^ 3 - |X ω| ^ 3), hpow6 (XK K ω), hpow6 (X ω)]
      have hB2_int_le : ∫ ω, (B ω) ^ 2 ∂μ ≤ 8 * ((5 * ∫ ω, (XK K ω) ^ 2 ∂μ) ^ 3 + ∫ ω, (X ω) ^ 6 ∂μ) := by
        have h6sum : Integrable (fun ω => 8 * ((XK K ω) ^ 6 + (X ω) ^ 6)) μ := (hXK6_int.add hX6_int).const_mul 8
        have hmono := integral_mono (hB_lp 2 (by simp)).integrable_sq h6sum hB_sq_le
        rw [integral_const_mul, integral_add hXK6_int hX6_int] at hmono; linarith
      have hcs : (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, (A ω) ^ 2 ∂μ) * (∫ ω, (B ω) ^ 2 ∂μ) := by
        have hinner := abs_real_inner_le_norm ((hA_lp 2 (by simp)).toLp A) ((hB_lp 2 (by simp)).toLp B)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hinner 2
        rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def] at hsq
        have h1 : ∫ ω, ⟪((hA_lp 2 (by simp)).toLp A : GFFSample → ℝ) ω, ((hB_lp 2 (by simp)).toLp B : GFFSample → ℝ) ω⟫_ℝ ∂μ =
            ∫ ω, A ω * B ω ∂μ := integral_congr_ae <|
          (MemLp.coeFn_toLp (hA_lp 2 (by simp))).mp <| (MemLp.coeFn_toLp (hB_lp 2 (by simp))).mono fun ω hB hA => by
            dsimp only; rw [hA, hB, RCLike.inner_apply, conj_trivial, mul_comm]
        have h2 : ∫ ω, ⟪((hA_lp 2 (by simp)).toLp A : GFFSample → ℝ) ω, ((hA_lp 2 (by simp)).toLp A : GFFSample → ℝ) ω⟫_ℝ ∂μ =
            ∫ ω, (A ω) ^ 2 ∂μ := integral_congr_ae <|
          (MemLp.coeFn_toLp (hA_lp 2 (by simp))).mono fun ω hA => by dsimp only; rw [hA, RCLike.inner_apply, conj_trivial, sq]
        have h3 : ∫ ω, ⟪((hB_lp 2 (by simp)).toLp B : GFFSample → ℝ) ω, ((hB_lp 2 (by simp)).toLp B : GFFSample → ℝ) ω⟫_ℝ ∂μ =
            ∫ ω, (B ω) ^ 2 ∂μ := integral_congr_ae <|
          (MemLp.coeFn_toLp (hB_lp 2 (by simp))).mono fun ω hB => by dsimp only; rw [hB, RCLike.inner_apply, conj_trivial, sq]
        rwa [h1, h2, h3] at hsq
      have hAB_eq : ∫ ω, (XK K ω) ^ 4 ∂μ - ∫ ω, (X ω) ^ 4 ∂μ = ∫ ω, A ω * B ω ∂μ := by
        rw [← integral_sub hXK4_int hX4_int]; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [A, B]; ring)
      rw [hAB_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hB2_int_le (integral_nonneg fun _ => sq_nonneg _)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_rhs : Tendsto (fun K : ℕ => Real.sqrt (∫ ω, (XK K ω - X ω) ^ 2 ∂μ) *
        Real.sqrt (8 * ((5 * ∫ ω, (XK K ω) ^ 2 ∂μ) ^ 3 + ∫ ω, (X ω) ^ 6 ∂μ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => Real.sqrt (∫ ω, (XK K ω - X ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2_lim
      have h2 : Tendsto (fun K : ℕ => Real.sqrt (8 * ((5 * ∫ ω, (XK K ω) ^ 2 ∂μ) ^ 3 + ∫ ω, (X ω) ^ 6 ∂μ))) atTop
          (𝓝 (Real.sqrt (8 * ((5 * ∫ ω, (X ω) ^ 2 ∂μ) ^ 3 + ∫ ω, (X ω) ^ 6 ∂μ)))) :=
        (Real.continuous_sqrt.tendsto _).comp
          ((((hX2_lim.const_mul 5).pow 3).add (tendsto_const_nhds (x := ∫ ω, (X ω) ^ 6 ∂μ))).const_mul 8)
      simpa using h1.mul h2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun K => by simpa [Real.norm_eq_abs] using hdiff_bd K) hlim_rhs
  have hU4_lim : Tendsto (fun K : ℕ => ∫ ω, (XK K ω) ^ 4 ∂μ - 3 * (∫ ω, (XK K ω) ^ 2 ∂μ) ^ 2) atTop
      (𝓝 (∫ ω, (X ω) ^ 4 ∂μ - 3 * (∫ ω, (X ω) ^ 2 ∂μ) ^ 2)) :=
    hX4_lim.sub ((hX2_lim.pow 2).const_mul 3)
  have hU4_X : ∫ ω, (X ω) ^ 4 ∂μ - 3 * (∫ ω, (X ω) ^ 2 ∂μ) ^ 2 = 0 :=
    tendsto_nhds_unique hU4_lim (tendsto_const_nhds.congr fun K => (dirWick_one_gaussian_u4_zero (L * m) hLm K hg_i).symm)
  rw [hS4, hS2]; linear_combination L ^ 8 * hU4_X

/-- **Exact Infinite-Volume Free-Field (`lam = 0`) Gaussian Baseline:**
under `DirichletHDMonotoneAndBounded m hm 0 le_rfl`, the infinite-volume free limit satisfies
`U₄(f, f, f, f) = 0` for every `f : TestFnR2`. -/
theorem dirHDInfSchwinger_free_u4_eq_zero {m : ℝ} {hm : 0 < m}
    (hMB : DirichletHDMonotoneAndBounded m hm 0 le_rfl) (f : TestFnR2) :
    dirHDInfSchwinger m hm 0 le_rfl 4 ![f, f, f, f] -
      3 * (dirHDInfSchwinger m hm 0 le_rfl 2 ![f, f]) ^ 2 = 0 := by
  have hsq : ∀ k : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((k : ℝ) + 1)) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
  have h4 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) 4 ![f, f, f, f]
  have h2 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) 2 ![f, f]
  have hlim := h4.sub ((h2.pow 2).const_mul 3)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => ?_)
  rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
  exact (dirHDSchwinger_free_u4_eq_zero m hm 0 (0, 0) ((k : ℝ) + 1) (by positivity) f).symm

/-- **Non-Gaussianity Exclusion Bridge:**
any strict connected 4-point negativity witness `U₄(h, h, h, h) < 0` on `dirHDInfSchwinger`
excludes every Gaussian field of ANY covariance `G : TestFnR2 → TestFnR2 → ℝ`. -/
theorem dirHDInf_not_gaussian_of_u4_neg {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    {h : TestFnR2}
    (hu4 : dirHDInfSchwinger m hm lam hlam 4 ![h, h, h, h] -
      3 * (dirHDInfSchwinger m hm lam hlam 2 ![h, h]) ^ 2 < 0)
    (G : TestFnR2 → TestFnR2 → ℝ) :
    ¬ ((∀ f g : TestFnR2, dirHDInfSchwinger m hm lam hlam 2 ![f, g] = G f g) ∧
       (∀ f : TestFnR2, dirHDInfSchwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2)) := by
  rintro ⟨h2, h4⟩; rw [h4 h, h2 h h] at hu4; linarith

end

end SymmetryPhysics.QFT2D.Phi42D
