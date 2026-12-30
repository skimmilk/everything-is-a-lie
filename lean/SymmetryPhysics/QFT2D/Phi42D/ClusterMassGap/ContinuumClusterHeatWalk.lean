/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenHeat

/-!
# 1D Random-Walk Representation and Semigroup Identities for `latticeHeat1D`

Establishes exact mass-spacing scaling for `freeLatticeGreen` and the Poissonized 1D simple
random-walk representation of `latticeHeat1D`:

1. **Exact Scaling (`freeLatticeGreen_scale`):**
   `freeLatticeGreen δ m z = freeLatticeGreen (m * δ) 1 z` for all `δ > 0`, `m > 0`, `z : ℤ × ℤ`.
2. **1D Walk Counts (`walk1DCount`, `walk1DCount_sum_exp`, `walk1DCount_add`, `walk1DCount_eq_fourier`):**
   nonnegativity, finite support, exponential generating function, Chapman–Kolmogorov convolution,
   and exact Fourier representation.
3. **Heat-Kernel Identities (`latticeHeat1D_eq_tsum_walk1D`, `latticeHeat1D_nonneg`,
   `tsum_exp_mul_latticeHeat1D`, `latticeHeat1D_semigroup`):**
   exact Poissonized series, pointwise nonnegativity, exact exponential moment, and exact
   Chapman–Kolmogorov semigroup identity for `latticeHeat1D`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Exact Mass-Spacing Scaling of `freeLatticeGreen` -/

/-- Exact scaling identity `G_{δ, ℝ²}(z; m) = G_{m δ, ℝ²}(z; 1)`. -/
theorem freeLatticeGreen_scale {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    freeLatticeGreen δ m z = freeLatticeGreen (m * δ) 1 z := by
  rw [freeLatticeGreen_eq_tsum_walkCount hδ hm z,
    freeLatticeGreen_eq_tsum_walkCount (mul_pos hm hδ) zero_lt_one z]
  refine tsum_congr fun n => ?_
  have hsq : δ ^ 2 * m ^ 2 = (m * δ) ^ 2 * 1 ^ 2 := by ring
  rw [hsq]

/-! ### 2. 1D Random Walk Counts -/

/-- Number of `n`-step nearest-neighbor walks on `ℤ` from `0` to `z`. -/
def walk1DCount : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => walk1DCount n (z + 1) + walk1DCount n (z - 1)

theorem walk1DCount_nonneg (n : ℕ) (z : ℤ) : 0 ≤ walk1DCount n z := by
  induction n generalizing z with
  | zero => unfold walk1DCount; split_ifs <;> norm_num
  | succ n ih => exact add_nonneg (ih _) (ih _)

theorem walk1DCount_eq_zero_of_lt {n : ℕ} {z : ℤ} (h : n < z.natAbs) : walk1DCount n z = 0 := by
  induction n generalizing z with
  | zero =>
    have hz : z ≠ 0 := fun h0 => by subst h0; simp at h
    simp [walk1DCount, hz]
  | succ n ih =>
    unfold walk1DCount
    rw [ih (by omega : n < (z + 1).natAbs), ih (by omega : n < (z - 1).natAbs), add_zero]

theorem walk1DCount_le_two_pow (n : ℕ) (z : ℤ) : walk1DCount n z ≤ (2 : ℝ) ^ n := by
  induction n generalizing z with
  | zero => unfold walk1DCount; split_ifs <;> norm_num
  | succ n ih => unfold walk1DCount; rw [pow_succ']; linarith [ih (z + 1), ih (z - 1)]

private lemma sum_Icc_shift_walk1D (n : ℕ) (c : ℤ) (hc : c = 1 ∨ c = -1) (F : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), F z * walk1DCount n (z + c) =
      ∑ w ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), F (w - c) * walk1DCount n w := by
  have hbij : ∑ z ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), F z * walk1DCount n (z + c) =
      ∑ w ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ) + c) ((n + 1 : ℕ) + c), F (w - c) * walk1DCount n w :=
    Finset.sum_nbij (fun z : ℤ => z + c)
      (fun z hz => by simp only [Finset.mem_Icc] at hz ⊢; omega)
      (fun a _ b _ h => by dsimp only at h; omega)
      (fun w hw => ⟨w - c, Finset.mem_coe.mpr (by simp only [Finset.mem_coe, Finset.mem_Icc] at hw ⊢; omega),
        by dsimp only; omega⟩)
      (fun z _ => by simp)
  rw [hbij]
  have hsub : Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Icc (-((n + 1 : ℕ) : ℤ) + c) ((n + 1 : ℕ) + c) := by
    rcases hc with rfl | rfl <;> exact Finset.Icc_subset_Icc (by omega) (by omega)
  exact (Finset.sum_subset hsub fun w _ hw => by
    simp only [Finset.mem_Icc] at hw
    rw [walk1DCount_eq_zero_of_lt (by omega : n < w.natAbs), mul_zero]).symm

theorem walk1DCount_sum_exp (n : ℕ) (η : ℝ) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.exp (η * (z : ℝ)) * walk1DCount n z =
      (Real.exp η + Real.exp (-η)) ^ n := by
  induction n with
  | zero => simp [walk1DCount]
  | succ n ih =>
    have h1 := sum_Icc_shift_walk1D n 1 (Or.inl rfl) (fun z => Real.exp (η * (z : ℝ)))
    have h2 := sum_Icc_shift_walk1D n (-1) (Or.inr rfl) (fun z => Real.exp (η * (z : ℝ)))
    have hr1 : ∑ w ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.exp (η * ((w - 1 : ℤ) : ℝ)) * walk1DCount n w =
        Real.exp (-η) * (Real.exp η + Real.exp (-η)) ^ n := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Int.cast_sub, Int.cast_one, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr2 : ∑ w ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.exp (η * ((w - (-1) : ℤ) : ℝ)) * walk1DCount n w =
        Real.exp η * (Real.exp η + Real.exp (-η)) ^ n := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hsub_eq : ∀ z : ℤ, z + (-1) = z - 1 := fun z => by omega
    simp only [walk1DCount, mul_add, Finset.sum_add_distrib]
    simp_rw [← hsub_eq]
    rw [h1, h2, hr1, hr2, pow_succ']; ring

theorem walk1DCount_add (a b : ℕ) (z : ℤ) :
    walk1DCount (a + b) z =
      ∑ w ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), walk1DCount a w * walk1DCount b (z - w) := by
  induction a generalizing z with
  | zero => simp [walk1DCount]
  | succ a ih =>
    have hlhs : walk1DCount (a + 1 + b) z = walk1DCount (a + b) (z + 1) + walk1DCount (a + b) (z - 1) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    rw [hlhs, ih (z + 1), ih (z - 1)]
    have h1 := sum_Icc_shift_walk1D a 1 (Or.inl rfl) (fun w => walk1DCount b (z - w))
    have h2 := sum_Icc_shift_walk1D a (-1) (Or.inr rfl) (fun w => walk1DCount b (z - w))
    have hrhs : ∑ w ∈ Finset.Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ),
          walk1DCount (a + 1) w * walk1DCount b (z - w) =
        (∑ w ∈ Finset.Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ), walk1DCount b (z - w) * walk1DCount a (w + 1)) +
        ∑ w ∈ Finset.Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ), walk1DCount b (z - w) * walk1DCount a (w + (-1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (walk1DCount a (w + 1) + walk1DCount a (w - 1)) * walk1DCount b (z - w) = _
      rw [show w + (-1) = w - 1 by omega]; ring
    rw [hrhs, h1, h2]
    congr 1
    · exact Finset.sum_congr rfl fun w _ => by rw [show z - (w - 1) = z + 1 - w by omega, mul_comm]
    · exact Finset.sum_congr rfl fun w _ => by rw [show z - (w - (-1)) = z - 1 - w by omega, mul_comm]

theorem walk1DCount_eq_fourier (n : ℕ) (z : ℤ) :
    walk1DCount n z = (2 * Real.pi)⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, (2 * Real.cos k) ^ n * Real.cos ((z : ℝ) * k) := by
  induction n generalizing z with
  | zero =>
    simp only [walk1DCount, pow_zero, one_mul]
    have htrig : ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) = if z = 0 then 2 * Real.pi else 0 := by
      by_cases hz : z = 0
      · subst hz; simp [two_mul]
      · rw [if_neg hz]
        have hne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
        have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
            HasDerivAt (fun s => Real.sin ((z : ℝ) * s) / (z : ℝ)) (Real.cos ((z : ℝ) * k)) k := fun k _ => by
          have hd : HasDerivAt (fun s => (z : ℝ) * s) (z : ℝ) k := by simpa using (hasDerivAt_id k).const_mul (z : ℝ)
          simpa [mul_div_cancel_right₀ _ hne] using ((Real.hasDerivAt_sin _).comp k hd).div_const (z : ℝ)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _),
          mul_neg, Real.sin_neg, Real.sin_int_mul_pi]; simp
    rw [htrig]; split_ifs
    · exact (inv_mul_cancel₀ (by positivity)).symm
    · simp
  | succ n ih =>
    unfold walk1DCount; rw [ih (z + 1), ih (z - 1), ← mul_add]; congr 1
    rw [← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    have hc : Real.cos (((z + 1 : ℤ) : ℝ) * k) + Real.cos (((z - 1 : ℤ) : ℝ) * k) =
        2 * Real.cos k * Real.cos ((z : ℝ) * k) := by
      rw [Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul,
        Real.cos_add, Real.cos_sub]; ring
    rw [pow_succ]; linear_combination (2 * Real.cos k) ^ n * hc

/-! ### 3. Poissonized Walk Series, Exponential Moment, and Semigroup Identity -/

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

/-- Exact Poissonized 1D random-walk representation of `latticeHeat1D δ t z`. -/
theorem latticeHeat1D_eq_tsum_walk1D {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    latticeHeat1D δ t z =
      δ⁻¹ * Real.exp (-2 * t * δ⁻¹ ^ 2) *
        ∑' n : ℕ, (t * δ⁻¹ ^ 2) ^ n / (n.factorial : ℝ) * walk1DCount n z := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let a : ℝ := t * δ⁻¹ ^ 2
  have ha : 0 ≤ a := by positivity
  have hrew_int : ∀ k : ℝ, Real.cos ((z : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2) =
      Real.exp (-2 * a) * (Real.exp (a * (2 * Real.cos k)) * Real.cos ((z : ℝ) * k)) := fun k => by
    have hcos : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (k / 2)
      have h2 := Real.sin_sq_add_cos_sq (k / 2)
      rw [show 2 * (k / 2) = k by ring] at h1; linarith
    have hexp_arg : -4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2 = -2 * a + a * (2 * Real.cos k) := by
      dsimp only [a]; nlinarith [hcos]
    rw [hexp_arg, Real.exp_add]; ring
  let g : ℕ → ℝ → ℝ := fun n k => (a ^ n / (n.factorial : ℝ)) * ((2 * Real.cos k) ^ n * Real.cos ((z : ℝ) * k))
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioc (-Real.pi) Real.pi) volume := fun n =>
    ((by unfold g; fun_prop : Continuous (g n)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hsum_term : ∀ n : ℕ, ∫ k in (-Real.pi)..Real.pi, g n k =
      2 * Real.pi * (a ^ n / (n.factorial : ℝ) * walk1DCount n z) := fun n => by
    dsimp only [g]; rw [intervalIntegral.integral_const_mul, walk1DCount_eq_fourier n z]
    field_simp [Real.pi_ne_zero]
  have hpt : ∀ k : ℝ, HasSum (fun n : ℕ => g n k) (Real.exp (a * (2 * Real.cos k)) * Real.cos ((z : ℝ) * k)) :=
    fun k => ((hasSum_real_exp (a * (2 * Real.cos k))).mul_right (Real.cos ((z : ℝ) * k))).congr_fun fun n => by
      dsimp only [g]; rw [mul_pow]; ring
  have hsumm_norm : Summable fun n : ℕ => ∫ k in Set.Ioc (-Real.pi) Real.pi, ‖g n k‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial (2 * a)).mul_left (2 * Real.pi))
    have hbd : ∀ k : ℝ, ‖g n k‖ ≤ (2 * a) ^ n / (n.factorial : ℝ) := fun k => by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_pow,
        abs_of_nonneg ha, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : (2 * |Real.cos k|) ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.abs_cos_le_one k]) n
      have h2 : (2 * |Real.cos k|) ^ n * |Real.cos ((z : ℝ) * k)| ≤ (2 : ℝ) ^ n :=
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
      calc a ^ n / (n.factorial : ℝ) * ((2 * |Real.cos k|) ^ n * |Real.cos ((z : ℝ) * k)|)
          ≤ a ^ n / (n.factorial : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * a) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
    calc ∫ k in Set.Ioc (-Real.pi) Real.pi, ‖g n k‖
        ≤ ∫ _k in Set.Ioc (-Real.pi) Real.pi, (2 * a) ^ n / (n.factorial : ℝ) :=
          setIntegral_mono_on (hg_int n).norm
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc fun k _ => hbd k
      _ = 2 * Real.pi * ((2 * a) ^ n / (n.factorial : ℝ)) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hint_tsum : ∫ k in (-Real.pi)..Real.pi, Real.exp (a * (2 * Real.cos k)) * Real.cos ((z : ℝ) * k) =
      ∑' n : ℕ, ∫ k in (-Real.pi)..Real.pi, g n k := by
    rw [intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle]
    exact (integral_congr_ae (Eventually.of_forall fun k => (hpt k).tsum_eq.symm)).trans
      (integral_tsum_of_summable_integral_norm hg_int hsumm_norm).symm
  unfold latticeHeat1D
  simp_rw [hrew_int, intervalIntegral.integral_const_mul, hint_tsum, hsum_term, tsum_mul_left]
  dsimp only [a]; field_simp [Real.pi_ne_zero, hδ.ne']

/-- Pointwise nonnegativity of the 1D lattice heat kernel `0 ≤ latticeHeat1D δ t z`. -/
theorem latticeHeat1D_nonneg {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    0 ≤ latticeHeat1D δ t z := by
  rw [latticeHeat1D_eq_tsum_walk1D hδ ht z]
  exact mul_nonneg (by positivity) (tsum_nonneg fun n => mul_nonneg (by positivity) (walk1DCount_nonneg n z))

theorem summable_latticeHeat1D_walk_term {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    Summable (fun n : ℕ => (t * δ⁻¹ ^ 2) ^ n / (n.factorial : ℝ) * walk1DCount n z) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (walk1DCount_nonneg n z))
    (fun n => (mul_le_mul_of_nonneg_left (walk1DCount_le_two_pow n z) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, ← mul_pow]))
    (Real.summable_pow_div_factorial (t * δ⁻¹ ^ 2 * 2))

private lemma tsum_exp_mul_walk1D_aux (a : ℝ) (ha : 0 ≤ a) (η : ℝ) :
    Summable (fun p : ℤ × ℕ =>
      Real.exp (-2 * a) * (Real.exp (η * (p.1 : ℝ)) * (a ^ p.2 / (p.2.factorial : ℝ) * walk1DCount p.2 p.1))) ∧
    ∑' z : ℤ, ∑' n : ℕ,
      Real.exp (-2 * a) * (Real.exp (η * (z : ℝ)) * (a ^ n / (n.factorial : ℝ) * walk1DCount n z)) =
      Real.exp (a * (Real.exp η + Real.exp (-η) - 2)) := by
  let f : ℤ → ℕ → ℝ := fun z n =>
    Real.exp (-2 * a) * (Real.exp (η * (z : ℝ)) * (a ^ n / (n.factorial : ℝ) * walk1DCount n z))
  have hf_nn : ∀ z n, 0 ≤ f z n := fun z n =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (walk1DCount_nonneg n z)))
  have hsum_z : ∀ n : ℕ, HasSum (fun z : ℤ => f z n)
      (Real.exp (-2 * a) * ((a * (Real.exp η + Real.exp (-η))) ^ n / (n.factorial : ℝ))) := fun n => by
    have hfin : ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f z n =
        Real.exp (-2 * a) * ((a * (Real.exp η + Real.exp (-η))) ^ n / (n.factorial : ℝ)) := by
      dsimp only [f]
      rw [← Finset.mul_sum, show ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          Real.exp (η * (z : ℝ)) * (a ^ n / (n.factorial : ℝ) * walk1DCount n z) =
        (a ^ n / (n.factorial : ℝ)) * ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          Real.exp (η * (z : ℝ)) * walk1DCount n z by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        walk1DCount_sum_exp n η, mul_pow a (Real.exp η + Real.exp (-η))]
      ring
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    simp only [Finset.mem_Icc] at hz
    dsimp only [f]; rw [walk1DCount_eq_zero_of_lt (by omega : n < z.natAbs)]; ring
  have hsum_outer : HasSum (fun n : ℕ => Real.exp (-2 * a) * ((a * (Real.exp η + Real.exp (-η))) ^ n / (n.factorial : ℝ)))
      (Real.exp (a * (Real.exp η + Real.exp (-η) - 2))) := by
    have h1 := (hasSum_real_exp (a * (Real.exp η + Real.exp (-η)))).mul_left (Real.exp (-2 * a))
    rw [← Real.exp_add, show -2 * a + a * (Real.exp η + Real.exp (-η)) = a * (Real.exp η + Real.exp (-η) - 2) by ring] at h1
    exact h1
  have hswap : Summable (fun p : ℕ × ℤ => f p.2 p.1) :=
    (summable_prod_of_nonneg (fun p => hf_nn p.2 p.1)).mpr
      ⟨fun n => (hsum_z n).summable, by simp_rw [fun n => (hsum_z n).tsum_eq]; exact hsum_outer.summable⟩
  have hprod : Summable (Function.uncurry f) :=
    (hswap.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
  refine ⟨hprod.congr fun ⟨_, _⟩ => rfl, ?_⟩
  change ∑' z : ℤ, ∑' n : ℕ, f z n = _
  rw [← Summable.tsum_comm hprod]; simp_rw [(hsum_z _).tsum_eq]; exact hsum_outer.tsum_eq

/-- Exact exponential moment of `latticeHeat1D δ t z` for any tilt `η : ℝ`. -/
theorem tsum_exp_mul_latticeHeat1D {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (η : ℝ) :
    Summable (fun z : ℤ => δ * Real.exp (η * (z : ℝ)) * latticeHeat1D δ t z) ∧
    ∑' z : ℤ, δ * Real.exp (η * (z : ℝ)) * latticeHeat1D δ t z =
      Real.exp (t * δ⁻¹ ^ 2 * (Real.exp η + Real.exp (-η) - 2)) := by
  have ha : 0 ≤ t * δ⁻¹ ^ 2 := by positivity
  obtain ⟨hprod, hval⟩ := tsum_exp_mul_walk1D_aux (t * δ⁻¹ ^ 2) ha η
  have hf_nn : ∀ p : ℤ × ℕ, 0 ≤ Real.exp (-2 * (t * δ⁻¹ ^ 2)) *
      (Real.exp (η * (p.1 : ℝ)) * ((t * δ⁻¹ ^ 2) ^ p.2 / (p.2.factorial : ℝ) * walk1DCount p.2 p.1)) :=
    fun p => mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (walk1DCount_nonneg _ _)))
  have heq_z : ∀ z : ℤ, ∑' n : ℕ, Real.exp (-2 * (t * δ⁻¹ ^ 2)) *
      (Real.exp (η * (z : ℝ)) * ((t * δ⁻¹ ^ 2) ^ n / (n.factorial : ℝ) * walk1DCount n z)) =
      δ * Real.exp (η * (z : ℝ)) * latticeHeat1D δ t z := fun z => by
    rw [tsum_mul_left, tsum_mul_left, latticeHeat1D_eq_tsum_walk1D hδ ht z]
    field_simp [hδ.ne']
  have hsum_z := ((summable_prod_of_nonneg hf_nn).mp hprod).2
  simp_rw [heq_z] at hsum_z hval
  exact ⟨hsum_z, hval⟩

private lemma tsum_walk1D_antidiag (a : ℝ) (ha : 0 ≤ a) (z : ℤ) :
    ∑' p : ℕ × ℕ, a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z =
      ∑' n : ℕ, (2 * a) ^ n / (n.factorial : ℝ) * walk1DCount n z := by
  let u : ℕ × ℕ → ℝ := fun p =>
    a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z
  have hu : Summable u := Summable.of_nonneg_of_le
    (fun p => mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
    (fun p => by
      dsimp only [u]
      calc a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z
          ≤ a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * (2 : ℝ) ^ (p.1 + p.2) :=
            mul_le_mul_of_nonneg_left (walk1DCount_le_two_pow _ _) (by positivity)
        _ = ((2 * a) ^ p.1 / (p.1.factorial : ℝ)) * ((2 * a) ^ p.2 / (p.2.factorial : ℝ)) := by
            rw [pow_add, pow_add, mul_pow 2 a, mul_pow 2 a]; ring)
    ((Real.summable_pow_div_factorial (2 * a)).mul_of_nonneg (Real.summable_pow_div_factorial (2 * a))
      (fun _ => by positivity) (fun _ => by positivity))
  let e_sig : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s => (s.2.1, s.1 - s.2.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, k⟩ => by
        refine Sigma.ext (by dsimp; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext rfl (by dsimp; omega) }
  rw [← e_sig.tsum_eq u, Summable.tsum_sigma' (f := fun s : (Σ n : ℕ, Fin (n + 1)) => u (e_sig s))
    (fun _ => (hasSum_fintype _).summable) (hu.comp_injective e_sig.injective)]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change ∑ b : Fin (n + 1), u (b.1, n - b.1) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => u (k, n - k))]
  have hbinom : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc ∑ k ∈ Finset.range (n + 1), u (k, n - k)
      = ∑ k ∈ Finset.range (n + 1), (((n.choose k : ℕ) : ℝ) * (a ^ n / (n.factorial : ℝ) * walk1DCount n z)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [u]; rw [Nat.add_sub_cancel' hkn]
        have hch : ((n.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
          rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hk_ne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
        have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
        rw [eq_div_of_mul_eq hk_ne hch]; field_simp [hk_ne, hn_ne]
    _ = (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℝ)) * (a ^ n / (n.factorial : ℝ) * walk1DCount n z) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 * a) ^ n / (n.factorial : ℝ) * walk1DCount n z := by rw [hbinom, mul_pow 2 a]; ring

private lemma tsum_semigroup_walk1D_aux (a : ℝ) (ha : 0 ≤ a) (z : ℤ) :
    Summable (fun q : ℤ × (ℕ × ℕ) =>
      (a ^ q.2.1 / (q.2.1.factorial : ℝ) * walk1DCount q.2.1 q.1) *
        (a ^ q.2.2 / (q.2.2.factorial : ℝ) * walk1DCount q.2.2 (z - q.1))) ∧
    ∑' w : ℤ, ∑' p : ℕ × ℕ,
      (a ^ p.1 / (p.1.factorial : ℝ) * walk1DCount p.1 w) *
        (a ^ p.2 / (p.2.factorial : ℝ) * walk1DCount p.2 (z - w)) =
      ∑' n : ℕ, (2 * a) ^ n / (n.factorial : ℝ) * walk1DCount n z := by
  let g : ℤ → ℕ × ℕ → ℝ := fun w p =>
    (a ^ p.1 / (p.1.factorial : ℝ) * walk1DCount p.1 w) *
      (a ^ p.2 / (p.2.factorial : ℝ) * walk1DCount p.2 (z - w))
  have hg_nn : ∀ w p, 0 ≤ g w p := fun w p =>
    mul_nonneg (mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
      (mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
  have hsum_w : ∀ p : ℕ × ℕ, HasSum (fun w : ℤ => g w p)
      (a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z) := fun p => by
    have hfin : ∑ w ∈ Finset.Icc (-(p.1 : ℤ)) (p.1 : ℤ), g w p =
        a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z := by
      dsimp only [g]; rw [walk1DCount_add p.1 p.2 z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_; rw [pow_add]; ring
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun w hw => ?_
    simp only [Finset.mem_Icc] at hw
    dsimp only [g]; rw [walk1DCount_eq_zero_of_lt (by omega : p.1 < w.natAbs)]; ring
  have hsum_ab : Summable (fun p : ℕ × ℕ =>
      a ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) * walk1DCount (p.1 + p.2) z) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
      (fun p => (mul_le_mul_of_nonneg_left (walk1DCount_le_two_pow _ _) (by positivity)).trans_eq
        (by rw [pow_add, pow_add, mul_pow 2 a, mul_pow 2 a]; ring))
      ((Real.summable_pow_div_factorial (2 * a)).mul_of_nonneg (Real.summable_pow_div_factorial (2 * a))
        (fun _ => by positivity) (fun _ => by positivity))
  have hg_swap : Summable (fun q : (ℕ × ℕ) × ℤ => g q.2 q.1) :=
    (summable_prod_of_nonneg (fun q => hg_nn q.2 q.1)).mpr
      ⟨fun p => (hsum_w p).summable, by simp_rw [fun p => (hsum_w p).tsum_eq]; exact hsum_ab⟩
  have hg_prod : Summable (Function.uncurry g) :=
    (hg_swap.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
  refine ⟨hg_prod.congr fun ⟨_, _⟩ => rfl, ?_⟩
  change ∑' w : ℤ, ∑' p : ℕ × ℕ, g w p = _
  rw [← Summable.tsum_comm hg_prod]; simp_rw [(hsum_w _).tsum_eq]; exact tsum_walk1D_antidiag a ha z

/-- Exact 1D Chapman–Kolmogorov semigroup identity for `latticeHeat1D`. -/
theorem latticeHeat1D_semigroup {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    Summable (fun w : ℤ => δ * latticeHeat1D δ (t / 2) w * latticeHeat1D δ (t / 2) (z - w)) ∧
    latticeHeat1D δ t z =
      ∑' w : ℤ, δ * latticeHeat1D δ (t / 2) w * latticeHeat1D δ (t / 2) (z - w) := by
  have ht2 : 0 ≤ t / 2 := by positivity
  have ha : 0 ≤ (t / 2) * δ⁻¹ ^ 2 := by positivity
  obtain ⟨hprod, hval⟩ := tsum_semigroup_walk1D_aux ((t / 2) * δ⁻¹ ^ 2) ha z
  have hg_nn : ∀ q : ℤ × (ℕ × ℕ), 0 ≤ ((t / 2 * δ⁻¹ ^ 2) ^ q.2.1 / (q.2.1.factorial : ℝ) * walk1DCount q.2.1 q.1) *
      ((t / 2 * δ⁻¹ ^ 2) ^ q.2.2 / (q.2.2.factorial : ℝ) * walk1DCount q.2.2 (z - q.1)) :=
    fun q => mul_nonneg (mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
      (mul_nonneg (by positivity) (walk1DCount_nonneg _ _))
  have hsum_w := ((summable_prod_of_nonneg hg_nn).mp hprod).2
  have heq_w : ∀ w : ℤ, (δ⁻¹ * Real.exp (-2 * t * δ⁻¹ ^ 2)) *
      ∑' p : ℕ × ℕ, ((t / 2 * δ⁻¹ ^ 2) ^ p.1 / (p.1.factorial : ℝ) * walk1DCount p.1 w) *
        ((t / 2 * δ⁻¹ ^ 2) ^ p.2 / (p.2.factorial : ℝ) * walk1DCount p.2 (z - w)) =
      δ * latticeHeat1D δ (t / 2) w * latticeHeat1D δ (t / 2) (z - w) := fun w => by
    have hprod_eq := tsum_mul_tsum_of_summable_norm
      (summable_latticeHeat1D_walk_term hδ ht2 w).norm (summable_latticeHeat1D_walk_term hδ ht2 (z - w)).norm
    rw [← hprod_eq, latticeHeat1D_eq_tsum_walk1D hδ ht2 w, latticeHeat1D_eq_tsum_walk1D hδ ht2 (z - w)]
    have hexp : Real.exp (-2 * t * δ⁻¹ ^ 2) =
        Real.exp (-2 * (t / 2) * δ⁻¹ ^ 2) * Real.exp (-2 * (t / 2) * δ⁻¹ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hδ.ne']
  refine ⟨(hsum_w.mul_left (δ⁻¹ * Real.exp (-2 * t * δ⁻¹ ^ 2))).congr heq_w, ?_⟩
  rw [latticeHeat1D_eq_tsum_walk1D hδ ht z, show t * δ⁻¹ ^ 2 = 2 * (t / 2 * δ⁻¹ ^ 2) by ring,
    ← hval, ← tsum_mul_left]
  exact tsum_congr heq_w

end

end SymmetryPhysics.QFT2D.Phi42D
