/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDDirEig

/-!
# `L²([0, 1]² × [0, 1]²)` Convergence of UV-Cutoff Dirichlet Covariance

Proves `tendsto_dirCov_L2`: the finite-mode Dirichlet covariance `dirCov m K` converges in
`L²([0, 1]² × [0, 1]²)` to `dirGreenKernelUnit m` as `K → ∞`, via the `ε`-regularized heat kernel
`G_ε` and Fatou's lemma as `ε → 0⁺`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma dirGreenKernelEps_eq_tsum {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∫ t in Set.Ioi ε, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2) =
      ∑' k : ℕ × ℕ, (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε) * (sin2D k z.1 * sin2D k z.2) := by
  let g : ℕ × ℕ → ℝ → ℝ := fun k t => Real.exp (-(dirEig m k) * t) * (sin2D k z.1 * sin2D k z.2)
  have hpt : ∀ t ∈ Set.Ioi ε, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2 =
      ∑' k : ℕ × ℕ, g k t := fun t ht => by
    have ht0 : 0 < t := lt_trans hε ht
    rw [dirHeatKernel1D_eq_tsum_sin ht0 z.1.1 z.2.1, dirHeatKernel1D_eq_tsum_sin ht0 z.1.2 z.2.2]
    have hs1d : ∀ a b : ℝ, Summable (fun n : ℕ => ‖Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n a * sin1D n b‖) :=
      fun a b => ((summable_exp_neg_pi_sq_nat ht0).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 : |sin1D n a| * |sin1D n b| ≤ 2 :=
          (mul_le_mul (abs_sin1D_le n a) (abs_sin1D_le n b) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq
            (Real.mul_self_sqrt (by norm_num))
        nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]
    rw [mul_assoc, tsum_mul_tsum_of_summable_norm (hs1d z.1.1 z.2.1) (hs1d z.1.2 z.2.2), ← tsum_mul_left]
    refine tsum_congr fun k => ?_; dsimp only [g]; unfold dirEig neuEig sin2D
    rw [show Real.exp (-(m ^ 2) * t) * (Real.exp (-(Real.pi ^ 2 * (k.1 : ℝ) ^ 2) * t) * sin1D k.1 z.1.1 * sin1D k.1 z.2.1 *
        (Real.exp (-(Real.pi ^ 2 * (k.2 : ℝ) ^ 2) * t) * sin1D k.2 z.1.2 * sin1D k.2 z.2.2)) =
      (Real.exp (-(m ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.1 : ℝ) ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.2 : ℝ) ^ 2) * t)) *
        (sin1D k.1 z.1.1 * sin1D k.2 z.1.2 * (sin1D k.1 z.2.1 * sin1D k.2 z.2.2)) by ring,
      ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hsum_ne_top : ∑' k : ℕ × ℕ, ∫⁻ t in Set.Ioi ε, ‖g k t‖ₑ ≠ ∞ := by
    have hbd : ∀ k : ℕ × ℕ, ∫⁻ t in Set.Ioi ε, ‖g k t‖ₑ ≤
        ENNReal.ofReal (4 * ((dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε))) := fun k => by
      have hint_k : IntegrableOn (fun t => 4 * Real.exp (-(dirEig m k) * t)) (Set.Ioi ε) volume :=
        (integrableOn_exp_mul_Ioi (by linarith [dirEig_pos hm k] : -(dirEig m k) < 0) ε).const_mul 4
      calc _ ≤ ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (4 * Real.exp (-(dirEig m k) * t)) :=
            lintegral_mono fun t => by
              rw [Real.enorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [g]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hs := mul_le_mul (abs_sin2D_le k z.1) (abs_sin2D_le k z.2) (abs_nonneg _) zero_le_two
              nlinarith [Real.exp_pos (-(dirEig m k) * t)]
        _ = ENNReal.ofReal (∫ t in Set.Ioi ε, 4 * Real.exp (-(dirEig m k) * t)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)).symm
        _ = ENNReal.ofReal (4 * ((dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε))) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [dirEig_pos hm k] : -(dirEig m k) < 0) ε]
            congr 1; field_simp [(dirEig_pos hm k).ne']
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (dirEig_pos hm k).le)
      (Real.exp_pos _).le)) ((summable_dirEig_inv_exp hm hε).mul_left 4)]
    exact ENNReal.ofReal_lt_top
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_tsum (f := g) (fun k => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).aestronglyMeasurable)
      hsum_ne_top]
  refine tsum_congr fun k => ?_; dsimp only [g]
  rw [integral_mul_const, integral_exp_mul_Ioi (by linarith [dirEig_pos hm k] : -(dirEig m k) < 0) ε]
  field_simp [(dirEig_pos hm k).ne']

private lemma summable_diag_prod {α : Type*} [DecidableEq α] {f : α → ℝ} (hf : Summable f) :
    Summable (fun p : α × α => if p.1 = p.2 then f p.1 else 0) := by
  rw [summable_iff_vanishing_norm]; intro s hs
  obtain ⟨t, ht⟩ := (summable_iff_vanishing_norm.mp hf) s hs
  refine ⟨t ×ˢ t, fun u hu => ?_⟩
  have hdisj : Disjoint ((u.filter fun p => p.1 = p.2).image Prod.fst) t := by
    rw [Finset.disjoint_left]; intro k hk hkt
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hab; have heq : a = b := hab.2; subst heq
    exact Finset.disjoint_left.mp hu hab.1 (Finset.mem_product.mpr ⟨hkt, hkt⟩)
  have hsum_u : ∑ p ∈ u, (if p.1 = p.2 then f p.1 else 0) =
      ∑ k ∈ (u.filter fun p => p.1 = p.2).image Prod.fst, f k := by
    rw [← Finset.sum_filter, Finset.sum_image]
    intro p hp q hq hpq; rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext hpq (by rw [← hp.2, ← hq.2, hpq])
  rw [hsum_u]; exact ht _ hdisj

private lemma integral_tsum_sin2D_sq_le (c : ℕ × ℕ → ℝ) (hsum_c : Summable (fun k : ℕ × ℕ => |c k|))
    (hsum_c2 : Summable (fun k : ℕ × ℕ => (c k) ^ 2)) :
    ∫ z in unitSquare ×ˢ unitSquare, (∑' k : ℕ × ℕ, c k * (sin2D k z.1 * sin2D k z.2)) ^ 2 ≤
      ∑' k : ℕ × ℕ, (c k) ^ 2 := by
  let U2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ unitSquare
  have hU2_vol : volume U2 = 1 := by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, one_mul]
  let f2 : (ℕ × ℕ) × (ℕ × ℕ) → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p z =>
    (c p.1 * c p.2) * ((sin2D p.1 z.1 * sin2D p.2 z.1) * (sin2D p.1 z.2 * sin2D p.2 z.2))
  have hsq_eq : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
      (∑' k : ℕ × ℕ, c k * (sin2D k z.1 * sin2D k z.2)) ^ 2 = ∑' p : (ℕ × ℕ) × (ℕ × ℕ), f2 p z := fun z => by
    rw [sq]
    have hs_z : Summable (fun k : ℕ × ℕ => ‖c k * (sin2D k z.1 * sin2D k z.2)‖) :=
      (hsum_c.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hs : |sin2D k z.1| * |sin2D k z.2| ≤ 4 :=
          (mul_le_mul (abs_sin2D_le k z.1) (abs_sin2D_le k z.2) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
        linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (c k))]
    rw [tsum_mul_tsum_of_summable_norm hs_z hs_z]; exact tsum_congr fun p => by dsimp [f2]; ring
  have hsum_ne_top : ∑' p : (ℕ × ℕ) × (ℕ × ℕ), ∫⁻ z in U2, ‖f2 p z‖ₑ ≠ ∞ := by
    have hbd : ∀ p : (ℕ × ℕ) × (ℕ × ℕ), ∫⁻ z in U2, ‖f2 p z‖ₑ ≤ ENNReal.ofReal (16 * (|c p.1| * |c p.2|)) := fun p => by
      calc _ ≤ ∫⁻ _z in U2, ENNReal.ofReal (16 * (|c p.1| * |c p.2|)) :=
            lintegral_mono fun z => by
              rw [Real.enorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [f2]; rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
              have hs1 : |sin2D p.1 z.1| * |sin2D p.2 z.1| ≤ 4 :=
                (mul_le_mul (abs_sin2D_le p.1 z.1) (abs_sin2D_le p.2 z.1) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
              have hs2 : |sin2D p.1 z.2| * |sin2D p.2 z.2| ≤ 4 :=
                (mul_le_mul (abs_sin2D_le p.1 z.2) (abs_sin2D_le p.2 z.2) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
              have hs16 : (|sin2D p.1 z.1| * |sin2D p.2 z.1|) * (|sin2D p.1 z.2| * |sin2D p.2 z.2|) ≤ 16 :=
                (mul_le_mul hs1 hs2 (by positivity) (by norm_num)).trans_eq (by norm_num)
              nlinarith [mul_nonneg (abs_nonneg (c p.1)) (abs_nonneg (c p.2))]
        _ = ENNReal.ofReal (16 * (|c p.1| * |c p.2|)) := by rw [setLIntegral_const, hU2_vol, mul_one]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((hsum_c.mul_of_nonneg hsum_c (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left 16)]
    exact ENNReal.ofReal_lt_top
  simp_rw [hsq_eq]
  rw [integral_tsum (f := f2) (fun p => (continuous_const.mul ((((continuous_sin2D p.1).comp continuous_fst).mul
    ((continuous_sin2D p.2).comp continuous_fst)).mul (((continuous_sin2D p.1).comp continuous_snd).mul
    ((continuous_sin2D p.2).comp continuous_snd)))).aestronglyMeasurable) hsum_ne_top]
  have hdiag : ∀ p : (ℕ × ℕ) × (ℕ × ℕ), ∫ z in U2, f2 p z =
      if p.1 = p.2 ∧ p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 then (c p.1) ^ 2 else 0 := fun p => by
    dsimp only [f2]
    rw [integral_const_mul, show U2 = unitSquare ×ˢ unitSquare from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun x => sin2D p.1 x * sin2D p.2 x) (g := fun y => sin2D p.1 y * sin2D p.2 y),
      integral_sin2D_mul_sin2D]
    split_ifs with h
    · rw [h.1, mul_one, mul_one, sq]
    · simp
  simp_rw [hdiag]
  have hs_if : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => if p.1 = p.2 ∧ p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 then (c p.1) ^ 2 else 0) :=
    (summable_diag_prod hsum_c2).of_nonneg_of_le (fun _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      fun p => by split_ifs <;> simp_all [sq_nonneg]
  rw [hs_if.tsum_prod' (fun b => summable_of_ne_finset_zero (s := {b}) fun l hl => by
    simp [Ne.symm (Finset.mem_singleton.not.mp hl)])]
  refine (hsum_c2.of_nonneg_of_le (fun k => tsum_nonneg fun l => by split_ifs; exact sq_nonneg _; exact le_rfl)
    fun k => by rw [tsum_eq_single k (fun l hl => by simp [Ne.symm hl])]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]).tsum_le_tsum
    (fun k => by rw [tsum_eq_single k (fun l hl => by simp [Ne.symm hl])]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hsum_c2

private lemma integral_dirGreenKernelEps_sub_dirCov_sq_le {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (K : ℕ) :
    ∫ z in unitSquare ×ˢ unitSquare,
        ((∫ t in Set.Ioi ε, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2) -
          dirCov m K z.1 z.2) ^ 2 ≤
      (∑ k ∈ Finset.Icc 0 K ×ˢ Finset.Icc 0 K, ((dirEig m k)⁻¹ * (1 - Real.exp (-(dirEig m k) * ε))) ^ 2) +
        ∑' k : ℕ × ℕ, if k ∈ Finset.Icc 0 K ×ˢ Finset.Icc 0 K then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2 := by
  let boxN : Finset (ℕ × ℕ) := Finset.Icc 0 K ×ˢ Finset.Icc 0 K
  let c : ℕ × ℕ → ℝ := fun k =>
    if k ∈ boxN then (dirEig m k)⁻¹ * (Real.exp (-(dirEig m k) * ε) - 1)
    else (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε)
  have hcov_eq : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), dirCov m K z.1 z.2 =
      ∑ k ∈ boxN, (dirEig m k)⁻¹ * (sin2D k z.1 * sin2D k z.2) := fun z => by
    rw [dirCov_eq_sin2D]
    exact Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => (n.1.1, n.2.1))
      (fun n _ => by simp [boxN]; omega)
      (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun k hk => by
        simp only [Finset.mem_coe, boxN, Finset.mem_product, Finset.mem_Icc] at hk
        exact ⟨(⟨k.1, by omega⟩, ⟨k.2, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
      (fun _ _ => rfl)
  have hsum_c : Summable (fun k : ℕ × ℕ => |c k|) := by
    have hs_fin : Summable (fun k : ℕ × ℕ => if k ∈ boxN then (dirEig m k)⁻¹ else 0) :=
      summable_of_ne_finset_zero (s := boxN) fun k hk => by simp [hk]
    refine ((summable_dirEig_inv_exp hm hε).add hs_fin).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
    dsimp only [c]; split_ifs with hk
    · rw [abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hm k))]
      have h1 : |Real.exp (-(dirEig m k) * ε) - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [Real.exp_pos (-(dirEig m k) * ε)],
         by linarith [Real.exp_le_one_iff.mpr (by nlinarith [dirEig_pos hm k] : -(dirEig m k) * ε ≤ 0)]⟩
      nlinarith [inv_pos.mpr (dirEig_pos hm k), Real.exp_pos (-(dirEig m k) * ε)]
    · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (dirEig_pos hm k).le) (Real.exp_pos _).le), add_zero]
  have hsum_c2 : Summable (fun k : ℕ × ℕ => (c k) ^ 2) :=
    (summable_dirEig_inv_sq hm).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      dsimp only [c]; split_ifs
      · rw [mul_pow]; have h1 : (Real.exp (-(dirEig m k) * ε) - 1) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [Real.exp_pos (-(dirEig m k) * ε)],
            by linarith [Real.exp_le_one_iff.mpr (by nlinarith [dirEig_pos hm k] : -(dirEig m k) * ε ≤ 0)]⟩)
        nlinarith [sq_nonneg (dirEig m k)⁻¹]
      · rw [mul_pow]
        have h1 : Real.exp (-(dirEig m k) * ε) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [dirEig_pos hm k]))
        nlinarith [sq_nonneg (dirEig m k)⁻¹]
  have hdiff_eq : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
      (∫ t in Set.Ioi ε, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2) -
        dirCov m K z.1 z.2 = ∑' k : ℕ × ℕ, c k * (sin2D k z.1 * sin2D k z.2) := fun z => by
    rw [dirGreenKernelEps_eq_tsum hm hε z, hcov_eq z]
    have hs1 : Summable (fun k : ℕ × ℕ => (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε) * (sin2D k z.1 * sin2D k z.2)) :=
      ((summable_dirEig_inv_exp hm hε).mul_left 4).of_norm_bounded fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hm k)), abs_of_pos (Real.exp_pos _)]
        have hs : |sin2D k z.1 * sin2D k z.2| ≤ 4 := by
          rw [abs_mul]; exact (mul_le_mul (abs_sin2D_le k z.1) (abs_sin2D_le k z.2) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
        have hnn : 0 ≤ (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε) := mul_nonneg (inv_nonneg.mpr (dirEig_pos hm k).le) (Real.exp_pos _).le
        linarith [mul_le_mul_of_nonneg_left hs hnn]
    have hs2 : Summable (fun k : ℕ × ℕ => if k ∈ boxN then (dirEig m k)⁻¹ * (sin2D k z.1 * sin2D k z.2) else 0) :=
      summable_of_ne_finset_zero (s := boxN) fun k hk => by simp [hk]
    have hfin_tsum : ∑ k ∈ boxN, (dirEig m k)⁻¹ * (sin2D k z.1 * sin2D k z.2) =
        ∑' k : ℕ × ℕ, if k ∈ boxN then (dirEig m k)⁻¹ * (sin2D k z.1 * sin2D k z.2) else 0 := by
      rw [tsum_eq_sum (s := boxN) (fun k hk => by simp [hk])]
      exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
    rw [hfin_tsum, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k => ?_; dsimp only [c]; split_ifs <;> ring
  simp_rw [hdiff_eq]
  refine (integral_tsum_sin2D_sq_le c hsum_c hsum_c2).trans ?_
  have hfin_c2 : Summable (fun k : ℕ × ℕ => if k ∈ boxN then (c k) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := boxN) fun k hk => by simp [hk]
  have htail_c2 : Summable (fun k : ℕ × ℕ => if k ∈ boxN then (0 : ℝ) else (c k) ^ 2) :=
    hsum_c2.of_nonneg_of_le (fun _ => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (fun _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have htail_eig : Summable (fun k : ℕ × ℕ => if k ∈ boxN then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2) :=
    (summable_dirEig_inv_sq hm).of_nonneg_of_le (fun _ => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (fun _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have hsplit_c2 : ∑' k : ℕ × ℕ, (c k) ^ 2 =
      (∑ k ∈ boxN, (c k) ^ 2) + ∑' k : ℕ × ℕ, if k ∈ boxN then (0 : ℝ) else (c k) ^ 2 := by
    have hadd := hfin_c2.tsum_add htail_c2
    have hfin_eq : (∑' k : ℕ × ℕ, if k ∈ boxN then (c k) ^ 2 else 0) = ∑ k ∈ boxN, (c k) ^ 2 :=
      (tsum_eq_sum (s := boxN) fun k hk => by simp [hk]).trans (Finset.sum_congr rfl fun k hk => if_pos hk)
    rw [hfin_eq] at hadd
    rw [← hadd]; exact tsum_congr fun k => by split_ifs <;> ring
  rw [hsplit_c2]
  refine add_le_add (Finset.sum_le_sum fun k hk => by dsimp only [c]; rw [if_pos hk]; ring_nf; exact le_rfl)
    (htail_c2.tsum_le_tsum (fun k => by
      split_ifs with hk
      · exact le_rfl
      · dsimp only [c]; simp only [hk, ↓reduceIte, mul_pow]
        have h1 : Real.exp (-(dirEig m k) * ε) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [dirEig_pos hm k]))
        nlinarith [sq_nonneg (dirEig m k)⁻¹]) htail_eig)

private lemma ae_unitOpenSquare_ne :
    ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume.restrict (unitSquare ×ˢ unitSquare)),
      z.1 ∈ unitOpenSquare ∧ z.2 ∈ unitOpenSquare ∧ z.1 ≠ z.2 := by
  have hdiag_zero : volume ({z : (ℝ × ℝ) × (ℝ × ℝ) | z.1 = z.2} : Set _) = 0 := by
    let D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.1.1 = z.2.1}
    have hD_meas : MeasurableSet D :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    refine measure_mono_null (fun z (hz : z.1 = z.2) => show z ∈ D from congrArg Prod.fst hz) ?_
    rw [Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    have h0 : ∀ x : ℝ × ℝ, volume (Prod.mk x ⁻¹' D) = 0 := fun x => by
      have hpre : Prod.mk x ⁻¹' D = {x.1} ×ˢ Set.univ := by ext y; simp [D, eq_comm]
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    simp_rw [h0]; exact lintegral_zero
  have hprod_open : ∀ᵐ z ∂(volume.restrict (unitSquare ×ˢ unitSquare)), z.1 ∈ unitOpenSquare ∧ z.2 ∈ unitOpenSquare := by
    have hEq : volume.restrict (unitSquare ×ˢ unitSquare) = volume.restrict (unitOpenSquare ×ˢ unitOpenSquare) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
      have h1 : volume.restrict unitSquare = volume.restrict unitOpenSquare := by
        rw [unitSquare, unitOpenSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      rw [h1]
    rw [hEq]
    exact ae_restrict_mem ((isOpen_Ioo.prod isOpen_Ioo).prod (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  have hne_ae : ∀ᵐ z ∂(volume.restrict (unitSquare ×ˢ unitSquare)), z.1 ≠ z.2 := by
    rw [ae_iff]
    have hset : {z : (ℝ × ℝ) × (ℝ × ℝ) | ¬z.1 ≠ z.2} = {z | z.1 = z.2} := by ext z; simp
    rw [hset]
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq hdiag_zero) bot_le
  filter_upwards [hprod_open, hne_ae] with z ⟨h1, h2⟩ h3; exact ⟨h1, h2, h3⟩

/-- `L²([0, 1]² × [0, 1]²)` integrability and convergence of `dirCov m K → dirGreenKernelUnit m`. -/
theorem tendsto_dirCov_L2 {m : ℝ} (hm : 0 < m) :
    (∀ K : ℕ, IntegrableOn (fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2)
      (unitSquare ×ˢ unitSquare) volume) ∧
    Tendsto (fun K : ℕ => ∫ z in unitSquare ×ˢ unitSquare,
      (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) atTop (nhds 0) := by
  let U2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ unitSquare
  let G_eps : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ε z =>
    ∫ t in Set.Ioi ε, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2
  let boxN : ℕ → Finset (ℕ × ℕ) := fun K => Finset.Icc 0 K ×ˢ Finset.Icc 0 K
  have hL2_K : ∀ K : ℕ, IntegrableOn (fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) U2 volume ∧
      ∫ z in U2, (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2 ≤
        ∑' k : ℕ × ℕ, if k ∈ boxN K then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2 := fun K => by
    let eps : ℕ → ℝ := fun r => ((r : ℝ) + 1)⁻¹
    have heps_pos : ∀ r, 0 < eps r := fun r => by dsimp [eps]; positivity
    have hpt_lim : ∀ᵐ z ∂(volume.restrict U2), Tendsto (fun r => G_eps (eps r) z) atTop (nhds (dirGreenKernelUnit m z.1 z.2)) := by
      filter_upwards [ae_unitOpenSquare_ne] with z ⟨h1, h2, h3⟩
      have hint := integrableOn_dirGreenKernelUnit_integrand hm h1 h2 h3
      let f : ℝ → ℝ := fun t => Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t z.1.1 z.2.1 * dirHeatKernel1D t z.1.2 z.2.2
      have hrew : ∀ r, G_eps (eps r) z = ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (eps r)).indicator f t := fun r => by
        dsimp only [G_eps, f]
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (heps_pos r).le)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun t => |f t|)
        (fun r => hint.1.indicator measurableSet_Ioi) hint.norm
        (fun r => Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; by_cases ht : t ∈ Set.Ioi (eps r) <;> simp [ht]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hev : ∀ᶠ r in atTop, eps r < t :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually (gt_mem_nhds ht)
      exact tendsto_const_nhds.congr' (hev.mono fun r hr => (Set.indicator_of_mem hr f).symm)
    have hcont_Geps : ∀ r, Continuous (G_eps (eps r)) := fun r => by
      have heq : G_eps (eps r) = fun z =>
          ∑' k : ℕ × ℕ, (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * eps r) * (sin2D k z.1 * sin2D k z.2) :=
        funext fun z => dirGreenKernelEps_eq_tsum hm (heps_pos r) z
      rw [heq]
      exact continuous_tsum (fun k => continuous_const.mul (((continuous_sin2D k).comp continuous_fst).mul
        ((continuous_sin2D k).comp continuous_snd))) ((summable_dirEig_inv_exp hm (heps_pos r)).mul_left 4) fun k z => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hm k)), abs_of_pos (Real.exp_pos _)]
        have hs : |sin2D k z.1 * sin2D k z.2| ≤ 4 := by
          rw [abs_mul]; exact (mul_le_mul (abs_sin2D_le k z.1) (abs_sin2D_le k z.2) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
        have hnn : 0 ≤ (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * eps r) :=
          mul_nonneg (inv_nonneg.mpr (dirEig_pos hm k).le) (Real.exp_pos _).le
        linarith [mul_le_mul_of_nonneg_left hs hnn]
    have hcont_cov : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m K z.1 z.2) :=
      continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
        (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)
    set tailK : ℝ := ∑' k : ℕ × ℕ, if k ∈ boxN K then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2
    have htailK_nn : 0 ≤ tailK := tsum_nonneg fun k => by split_ifs; exact le_rfl; exact sq_nonneg _
    have hlint_le : ∫⁻ z in U2, ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) ≤ ENNReal.ofReal tailK := by
      have hae_lim : (fun z => ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2)) =ᵐ[volume.restrict U2]
          fun z => liminf (fun r => ENNReal.ofReal ((G_eps (eps r) z - dirCov m K z.1 z.2) ^ 2)) atTop :=
        hpt_lim.mono fun z hz => by
          have hsq : Tendsto (fun r => (G_eps (eps r) z - dirCov m K z.1 z.2) ^ 2) atTop
              (nhds ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2)) := by
            have := (hz.sub_const (dirCov m K z.1 z.2)).pow 2
            rwa [show (dirGreenKernelUnit m z.1 z.2 - dirCov m K z.1 z.2) ^ 2 =
              (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2 by ring] at this
          exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq).liminf_eq).symm
      rw [lintegral_congr_ae hae_lim]
      refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp
        (((hcont_Geps r).sub hcont_cov).pow 2).measurable).aemeasurable).trans ?_
      have hbd_r : ∀ r, ∫⁻ z in U2, ENNReal.ofReal ((G_eps (eps r) z - dirCov m K z.1 z.2) ^ 2) ≤
          ENNReal.ofReal ((∑ k ∈ boxN K, ((dirEig m k)⁻¹ * (1 - Real.exp (-(dirEig m k) * eps r))) ^ 2) + tailK) := fun r => by
        have hint_r : IntegrableOn (fun z => (G_eps (eps r) z - dirCov m K z.1 z.2) ^ 2) U2 volume :=
          (((hcont_Geps r).sub hcont_cov).pow 2).continuousOn.integrableOn_compact
            ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (integral_dirGreenKernelEps_sub_dirCov_sq_le hm (heps_pos r) K)
      have hr_tendsto : Tendsto (fun r => ENNReal.ofReal
          ((∑ k ∈ boxN K, ((dirEig m k)⁻¹ * (1 - Real.exp (-(dirEig m k) * eps r))) ^ 2) + tailK)) atTop (nhds (ENNReal.ofReal tailK)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hsum0 : Tendsto (fun r => ∑ k ∈ boxN K, ((dirEig m k)⁻¹ * (1 - Real.exp (-(dirEig m k) * eps r))) ^ 2) atTop (nhds 0) := by
          rw [show (0 : ℝ) = ∑ _k ∈ boxN K, (0 : ℝ) by simp]
          refine tendsto_finsetSum _ fun k _ => ?_
          have h1 : Tendsto (fun r => Real.exp (-(dirEig m k) * eps r)) atTop (nhds 1) := by
            have h0 : Tendsto (fun r => -(dirEig m k) * eps r) atTop (nhds 0) := by
              simpa using (tendsto_const_nhds (x := -(dirEig m k))).mul
                (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            simpa [Function.comp_def, neg_mul] using Real.continuous_exp.continuousAt.tendsto.comp h0
          have h2 : Tendsto (fun r => (dirEig m k)⁻¹ * (1 - Real.exp (-(dirEig m k) * eps r))) atTop (nhds 0) := by
            simpa using (tendsto_const_nhds (x := (dirEig m k)⁻¹)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
          simpa using h2.pow 2
        simpa using hsum0.add (tendsto_const_nhds (x := tailK))
      exact (liminf_le_liminf (Eventually.of_forall hbd_r)).trans_eq hr_tendsto.liminf_eq
    have hint_diff : IntegrableOn (fun z => (dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) U2 volume := by
      refine ⟨((hcont_cov.measurable.sub (measurable_dirGreenKernelUnit m)).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, show (∫⁻ z in U2, ‖(dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2‖ₑ) =
          ∫⁻ z in U2, ENNReal.ofReal ((dirCov m K z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) from
        lintegral_congr fun _ => Real.enorm_eq_ofReal (sq_nonneg _)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ => sq_nonneg _)] at hlint_le
    exact ⟨hint_diff, (ENNReal.ofReal_le_ofReal_iff htailK_nn).mp hlint_le⟩
  refine ⟨fun K => (hL2_K K).1, squeeze_zero (fun K => integral_nonneg fun _ => sq_nonneg _) (fun K => (hL2_K K).2) ?_⟩
  have hsum_all := summable_dirEig_inv_sq hm
  have hlim_sum : Tendsto (fun K : ℕ => ∑ k ∈ boxN K, (dirEig m k)⁻¹ ^ 2) atTop (nhds (∑' k : ℕ × ℕ, (dirEig m k)⁻¹ ^ 2)) := by
    refine hsum_all.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s =>
      ⟨s.sup (fun k => max k.1 k.2), fun K hK k hk => ?_⟩)
    have hle : max k.1 k.2 ≤ K := (Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hk).trans hK
    simp only [boxN, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, (le_max_left _ _).trans hle⟩, ⟨Nat.zero_le _, (le_max_right _ _).trans hle⟩⟩
  have htail_eq : ∀ K : ℕ, (∑' k : ℕ × ℕ, if k ∈ boxN K then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2) =
      (∑' k : ℕ × ℕ, (dirEig m k)⁻¹ ^ 2) - ∑ k ∈ boxN K, (dirEig m k)⁻¹ ^ 2 := fun K => by
    have hfin : Summable (fun k : ℕ × ℕ => if k ∈ boxN K then (dirEig m k)⁻¹ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := boxN K) fun k hk => by simp [hk]
    have hadd : (∑' k : ℕ × ℕ, if k ∈ boxN K then (dirEig m k)⁻¹ ^ 2 else 0) +
        (∑' k : ℕ × ℕ, if k ∈ boxN K then (0 : ℝ) else (dirEig m k)⁻¹ ^ 2) =
        ∑' k : ℕ × ℕ, (dirEig m k)⁻¹ ^ 2 := by
      rw [← hfin.tsum_add (hsum_all.of_nonneg_of_le (fun _ => by split_ifs; exact le_rfl; exact sq_nonneg _)
        (fun _ => by split_ifs; exact sq_nonneg _; exact le_rfl))]
      exact tsum_congr fun k => by split_ifs <;> ring
    rw [tsum_eq_sum (s := boxN K) (fun k hk => by simp [hk]), Finset.sum_congr rfl fun k hk => if_pos hk] at hadd; linarith
  simp_rw [htail_eq]
  have hsub := (tendsto_const_nhds (x := ∑' k : ℕ × ℕ, (dirEig m k)⁻¹ ^ 2)).sub hlim_sum
  rwa [sub_self] at hsub

end

end SymmetryPhysics.QFT2D.Phi42D
