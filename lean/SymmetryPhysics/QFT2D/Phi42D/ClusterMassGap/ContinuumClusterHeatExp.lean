/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterHeatWalk

/-!
# Uniform-in-`δ` Exponential Off-Diagonal Decay of `latticeHeat1D` and `freeLatticeGreen`

Combines the Poissonized 1D walk semigroup and exponential moment (`ContinuumClusterHeatWalk`)
with `abs_latticeHeat1D_le_inv_sqrt` and `abs_latticeHeat1D_le_ibp` (`LatticeDirichletGreenHeat`)
to prove uniform-in-`δ` exponential off-diagonal decay:

1. `latticeHeat1D_exp_le`: `0 ≤ latticeHeat1D δ t z ≤ (4 * heatGaussConst / √t) * exp (-η * |z| + 4 * t * δ⁻² * η²)`.
2. `latticeHeat1D_geom_exp_le`: `latticeHeat1D δ t z ≤ (2 * √(heatGaussConst * heatIbpConst) / |δ * z|) * exp (-(η / 2) * |z| + 2 * t * δ⁻² * η²)` for `z ≠ 0`.
3. `freeLatticeGreen_exp_le`: for `0 < δ`, `0 < m`, `m * δ ≤ 1`, and `z ≠ 0`,
   `freeLatticeGreen δ m z ≤ (freeGreenExpConst / (m * max |δ * z.1| |δ * z.2|)) * exp (-(m / 8) * (δ * (|z.1| + |z.2|)))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-- Elementary bound `exp u + exp (-u) - 2 ≤ 2 * u²` for `|u| ≤ 1`. -/
theorem exp_add_exp_neg_sub_two_le {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u + Real.exp (-u) - 2 ≤ 2 * u ^ 2 := by
  have h1 : ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 := fun x hx => by
    have hle := Real.exp_bound (x := x) hx (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hle
    have hab : Real.exp x - (1 + x + x ^ 2 / 2) ≤ |x| ^ 3 * (4 / (6 * 3)) :=
      (le_abs_self _).trans (by simpa [Nat.factorial] using hle)
    have hx3 : |x| ^ 3 ≤ x ^ 2 := by
      have : |x| ^ 3 = x ^ 2 * |x| := by rw [pow_succ, sq_abs]
      nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  linarith [h1 u hu, h1 (-u) (by rwa [abs_neg]), sq_nonneg u]

/-- **1D Lattice Heat-Kernel Exponential Decay (`latticeHeat1D_exp_le`):**
for `0 < δ`, `0 < t`, `z : ℤ`, and `0 ≤ η` with `2 * η ≤ 1`:
`latticeHeat1D δ t z ≤ (4 * heatGaussConst / √t) * exp (-η * |z| + 4 * t * δ⁻¹ ^ 2 * η ^ 2)`. -/
theorem latticeHeat1D_exp_le {δ t η : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hη0 : 0 ≤ η) (hη1 : 2 * η ≤ 1) (z : ℤ) :
    latticeHeat1D δ t z ≤
      (4 * heatGaussConst / Real.sqrt t) * Real.exp (-η * |(z : ℝ)| + 4 * t * δ⁻¹ ^ 2 * η ^ 2) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hsemi := latticeHeat1D_semigroup hδ ht.le z
  have hmom_pos := tsum_exp_mul_latticeHeat1D hδ ht2.le (2 * η)
  have hmom_neg := tsum_exp_mul_latticeHeat1D hδ ht2.le (-(2 * η))
  let M : ℝ := Real.sqrt 2 * heatGaussConst / Real.sqrt t
  have hM_nn : 0 ≤ M := by have := heatGaussConst_pos; positivity
  have hbd_K : ∀ u : ℤ, latticeHeat1D δ (t / 2) u ≤ M := fun u => by
    have h1 := (le_abs_self _).trans (abs_latticeHeat1D_le_inv_sqrt hδ ht2 u)
    rw [Real.sqrt_div ht.le, div_div_eq_mul_div, mul_comm] at h1
    simpa [M, mul_div_assoc] using h1
  have hexp_abs : ∀ w : ℤ, Real.exp (η * |(z : ℝ)|) ≤
      (Real.exp (2 * η * (w : ℝ)) + Real.exp (-(2 * η) * (w : ℝ)) +
        Real.exp (2 * η * ((z - w : ℤ) : ℝ)) + Real.exp (-(2 * η) * ((z - w : ℤ) : ℝ))) / 2 := fun w => by
    have htri : |(z : ℝ)| ≤ |(w : ℝ)| + |((z - w : ℤ) : ℝ)| := by
      have : (z : ℝ) = (w : ℝ) + ((z - w : ℤ) : ℝ) := by push_cast; ring
      rw [this]; exact abs_add_le _ _
    have h1 : Real.exp (η * |(z : ℝ)|) ≤ Real.exp (η * |(w : ℝ)|) * Real.exp (η * |((z - w : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (η * |(w : ℝ)|) * Real.exp (η * |((z - w : ℤ) : ℝ)|) ≤
        (Real.exp (2 * η * |(w : ℝ)|) + Real.exp (2 * η * |((z - w : ℤ) : ℝ)|)) / 2 := by
      have hsq : Real.exp (η * |(w : ℝ)|) ^ 2 = Real.exp (2 * η * |(w : ℝ)|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hsq' : Real.exp (η * |((z - w : ℤ) : ℝ)|) ^ 2 = Real.exp (2 * η * |((z - w : ℤ) : ℝ)|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith [sq_nonneg (Real.exp (η * |(w : ℝ)|) - Real.exp (η * |((z - w : ℤ) : ℝ)|))]
    have habs : ∀ u : ℝ, Real.exp (2 * η * |u|) ≤ Real.exp (2 * η * u) + Real.exp (-(2 * η) * u) := fun u => by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-(2 * η) * u)]
      · rw [abs_of_nonpos hu, show 2 * η * -u = -(2 * η) * u by ring]; linarith [Real.exp_pos (2 * η * u)]
    linarith [habs (w : ℝ), habs ((z - w : ℤ) : ℝ)]
  have hsum_term : ∀ w : ℤ,
      Real.exp (η * |(z : ℝ)|) * (δ * latticeHeat1D δ (t / 2) w * latticeHeat1D δ (t / 2) (z - w)) ≤
      (M / 2) * (δ * Real.exp (2 * η * (w : ℝ)) * latticeHeat1D δ (t / 2) w +
        δ * Real.exp (-(2 * η) * (w : ℝ)) * latticeHeat1D δ (t / 2) w +
        δ * Real.exp (2 * η * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w) +
        δ * Real.exp (-(2 * η) * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w)) := fun w => by
    have hk1 := latticeHeat1D_nonneg hδ ht2.le w
    have hk2 := latticeHeat1D_nonneg hδ ht2.le (z - w)
    have h1 := mul_le_mul_of_nonneg_right (hexp_abs w) (mul_nonneg (mul_nonneg hδ.le hk1) hk2)
    have hm1 := mul_le_mul_of_nonneg_left (hbd_K (z - w)) (mul_nonneg (mul_nonneg hδ.le (Real.exp_pos (2 * η * (w : ℝ))).le) hk1)
    have hm2 := mul_le_mul_of_nonneg_left (hbd_K (z - w)) (mul_nonneg (mul_nonneg hδ.le (Real.exp_pos (-(2 * η) * (w : ℝ))).le) hk1)
    have hm3 := mul_le_mul_of_nonneg_left (hbd_K w) (mul_nonneg (mul_nonneg hδ.le (Real.exp_pos (2 * η * ((z - w : ℤ) : ℝ))).le) hk2)
    have hm4 := mul_le_mul_of_nonneg_left (hbd_K w) (mul_nonneg (mul_nonneg hδ.le (Real.exp_pos (-(2 * η) * ((z - w : ℤ) : ℝ))).le) hk2)
    linarith
  let e_sub : ℤ ≃ ℤ := Equiv.subLeft z
  have hmom_pos' : Summable (fun w : ℤ => δ * Real.exp (2 * η * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w)) :=
    hmom_pos.1.comp_injective e_sub.injective
  have hmom_neg' : Summable (fun w : ℤ => δ * Real.exp (-(2 * η) * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w)) :=
    hmom_neg.1.comp_injective e_sub.injective
  have hsum_rhs := (((hmom_pos.1.add hmom_neg.1).add hmom_pos').add hmom_neg').mul_left (M / 2)
  have htsum_le := Summable.tsum_le_tsum hsum_term (hsemi.1.mul_left _) hsum_rhs
  have hsh_pos : ∑' w : ℤ, δ * Real.exp (2 * η * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w) =
      ∑' u : ℤ, δ * Real.exp (2 * η * (u : ℝ)) * latticeHeat1D δ (t / 2) u :=
    e_sub.tsum_eq (fun u : ℤ => δ * Real.exp (2 * η * (u : ℝ)) * latticeHeat1D δ (t / 2) u)
  have hsh_neg : ∑' w : ℤ, δ * Real.exp (-(2 * η) * ((z - w : ℤ) : ℝ)) * latticeHeat1D δ (t / 2) (z - w) =
      ∑' u : ℤ, δ * Real.exp (-(2 * η) * (u : ℝ)) * latticeHeat1D δ (t / 2) u :=
    e_sub.tsum_eq (fun u : ℤ => δ * Real.exp (-(2 * η) * (u : ℝ)) * latticeHeat1D δ (t / 2) u)
  rw [tsum_mul_left, ← hsemi.2, tsum_mul_left,
    Summable.tsum_add ((hmom_pos.1.add hmom_neg.1).add hmom_pos') hmom_neg',
    Summable.tsum_add (hmom_pos.1.add hmom_neg.1) hmom_pos',
    Summable.tsum_add hmom_pos.1 hmom_neg.1, hsh_pos, hsh_neg, hmom_pos.2, hmom_neg.2] at htsum_le
  have hsym : Real.exp (-(2 * η)) + Real.exp (-(-(2 * η))) - 2 = Real.exp (2 * η) + Real.exp (-(2 * η)) - 2 := by
    rw [neg_neg, add_comm]
  rw [hsym] at htsum_le
  have hcosh := exp_add_exp_neg_sub_two_le (u := 2 * η) (by rw [abs_of_nonneg (by linarith)]; exact hη1)
  have hexp_bd : Real.exp (t / 2 * δ⁻¹ ^ 2 * (Real.exp (2 * η) + Real.exp (-(2 * η)) - 2)) ≤
      Real.exp (4 * t * δ⁻¹ ^ 2 * η ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht2.le (sq_nonneg δ⁻¹)])
  have h2M : 2 * M ≤ 4 * heatGaussConst / Real.sqrt t := by
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp only [M]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [heatGaussConst_pos]) (Real.sqrt_nonneg t)
  have hcomb : Real.exp (η * |(z : ℝ)|) * latticeHeat1D δ t z ≤
      4 * heatGaussConst / Real.sqrt t * Real.exp (4 * t * δ⁻¹ ^ 2 * η ^ 2) := by
    nlinarith [hM_nn, hexp_bd, Real.exp_pos (4 * t * δ⁻¹ ^ 2 * η ^ 2)]
  have hfin := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-η * |(z : ℝ)|)).le
  rw [← mul_assoc, ← Real.exp_add, show -η * |(z : ℝ)| + η * |(z : ℝ)| = 0 by ring, Real.exp_zero, one_mul] at hfin
  exact hfin.trans_eq (by rw [mul_left_comm, ← Real.exp_add])

/-- Geometric-mean `|δ z|⁻¹` exponential bound on `latticeHeat1D δ t z` for `z ≠ 0` (cancelling `√t`). -/
theorem latticeHeat1D_geom_exp_le {δ t η : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hη0 : 0 ≤ η) (hη1 : 2 * η ≤ 1)
    {z : ℤ} (hz : z ≠ 0) :
    latticeHeat1D δ t z ≤
      (2 * Real.sqrt (heatGaussConst * heatIbpConst) / |δ * (z : ℝ)|) *
        Real.exp (-(η / 2) * |(z : ℝ)| + 2 * t * δ⁻¹ ^ 2 * η ^ 2) := by
  have hdz_pos : 0 < |δ * (z : ℝ)| := abs_pos.mpr (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hz))
  have h1 := latticeHeat1D_exp_le hδ ht hη0 hη1 z
  have h2 : latticeHeat1D δ t z ≤ heatIbpConst * Real.sqrt t / |δ * (z : ℝ)| ^ 2 := by
    have hibp := abs_latticeHeat1D_le_ibp hδ ht z
    rw [abs_mul, abs_pow, sq_abs, abs_of_nonneg (latticeHeat1D_nonneg hδ ht.le z)] at hibp
    rw [le_div_iff₀ (sq_pos_of_pos hdz_pos), sq_abs]; linarith
  have hsq : (latticeHeat1D δ t z) ^ 2 ≤
      ((2 * Real.sqrt (heatGaussConst * heatIbpConst) / |δ * (z : ℝ)|) *
        Real.exp (-(η / 2) * |(z : ℝ)| + 2 * t * δ⁻¹ ^ 2 * η ^ 2)) ^ 2 := by
    rw [sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg heatGaussConst_pos.le heatIbpConst_pos.le),
      ← Real.exp_nat_mul]
    have hmul := mul_le_mul h1 h2 (latticeHeat1D_nonneg hδ ht.le z) (by have := heatGaussConst_pos; positivity)
    refine hmul.trans_eq ?_
    have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have h2e : ((2 : ℕ) : ℝ) * (-(η / 2) * |(z : ℝ)| + 2 * t * δ⁻¹ ^ 2 * η ^ 2) =
        -η * |(z : ℝ)| + 4 * t * δ⁻¹ ^ 2 * η ^ 2 := by push_cast; ring
    rw [h2e]; field_simp [hrt, hdz_pos.ne']; ring
  have hrhs_nn : 0 ≤ (2 * Real.sqrt (heatGaussConst * heatIbpConst) / |δ * (z : ℝ)|) *
      Real.exp (-(η / 2) * |(z : ℝ)| + 2 * t * δ⁻¹ ^ 2 * η ^ 2) := by
    have := heatGaussConst_pos; have := heatIbpConst_pos; positivity
  exact le_of_sq_le_sq hsq hrhs_nn

/-- Explicit constant in the uniform-in-`δ` off-diagonal exponential bound for `freeLatticeGreen`. -/
def freeGreenExpConst : ℝ :=
  24 * Real.sqrt 2 * heatGaussConst * Real.sqrt (heatGaussConst * heatIbpConst)

theorem freeGreenExpConst_pos : 0 < freeGreenExpConst := by
  unfold freeGreenExpConst; have := heatGaussConst_pos; have := heatIbpConst_pos; positivity

private lemma integral_Ioi_inv_sqrt_exp_neg_mul_le {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-a * t)) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ * Real.exp (-a * t) ≤ 3 / Real.sqrt a := by
  have hunion : Set.Ioc (0 : ℝ) a⁻¹ ∪ Set.Ioi a⁻¹ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr ha.le)
  have hmeas : Measurable (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-a * t)) :=
    (Real.continuous_sqrt.measurable.inv).mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have h1_int : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Ioc 0 a⁻¹) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := a⁻¹)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr ha.le)] at h
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
  have h1 : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-a * t)) (Set.Ioc 0 a⁻¹) volume :=
    h1_int.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
  have h2 : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-a * t)) (Set.Ioi a⁻¹) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) a⁻¹).const_mul (Real.sqrt a)).mono'
      hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [show Real.sqrt a = (Real.sqrt a⁻¹)⁻¹ by rw [Real.sqrt_inv, inv_inv]]
        exact inv_anti₀ (Real.sqrt_pos.mpr (inv_pos.mpr ha)) (Real.sqrt_le_sqrt ht.le))
  have hint : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-a * t)) (Set.Ioi 0) volume := by
    rw [← hunion]; exact h1.union h2
  refine ⟨hint, ?_⟩
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have hi1 : ∫ t in Set.Ioc (0 : ℝ) a⁻¹, (Real.sqrt t)⁻¹ * Real.exp (-a * t) ≤ 2 / Real.sqrt a := by
    have hle := setIntegral_mono_on h1 h1_int measurableSet_Ioc fun t ht =>
      mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    have hval : ∫ t in Set.Ioc (0 : ℝ) a⁻¹, (Real.sqrt t)⁻¹ = 2 / Real.sqrt a := by
      rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr ha.le)]
      have hcongr : ∫ t in (0 : ℝ)..a⁻¹, (Real.sqrt t)⁻¹ = ∫ t in (0 : ℝ)..a⁻¹, t ^ (-(1 / 2 : ℝ)) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le (inv_nonneg.mpr ha.le)] at ht
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le])
      rw [hcongr, integral_rpow (Or.inl (by norm_num))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        ← Real.sqrt_eq_rpow, Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr ha).ne']
    linarith
  have hi2 : ∫ t in Set.Ioi a⁻¹, (Real.sqrt t)⁻¹ * Real.exp (-a * t) ≤ 1 / Real.sqrt a := by
    calc ∫ t in Set.Ioi a⁻¹, (Real.sqrt t)⁻¹ * Real.exp (-a * t)
        ≤ ∫ t in Set.Ioi a⁻¹, Real.sqrt a * Real.exp (-a * t) :=
          setIntegral_mono_on h2 ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) a⁻¹).const_mul _) measurableSet_Ioi fun t ht => by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [show Real.sqrt a = (Real.sqrt a⁻¹)⁻¹ by rw [Real.sqrt_inv, inv_inv]]
            exact inv_anti₀ (Real.sqrt_pos.mpr (inv_pos.mpr ha)) (Real.sqrt_le_sqrt ht.le)
      _ = Real.sqrt a * (Real.exp (-a * a⁻¹) * a⁻¹) := by rw [integral_const_mul, integral_Ioi_exp_neg_mul ha a⁻¹]
      _ ≤ Real.sqrt a * (1 * a⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by rw [neg_mul, mul_inv_cancel₀ ha.ne']; norm_num)) (by positivity))
            (Real.sqrt_nonneg a)
      _ = 1 / Real.sqrt a := by
            rw [one_mul, div_eq_mul_inv, one_mul]
            have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
            field_simp [(Real.sqrt_pos.mpr ha).ne', ha.ne']; linarith
  have hsum : 2 / Real.sqrt a + 1 / Real.sqrt a = 3 / Real.sqrt a := by ring
  linarith

/-- **Uniform-in-`δ` Exponential Off-Diagonal Decay of `freeLatticeGreen`:**
for every `0 < δ`, `0 < m` with `m * δ ≤ 1`, and every `z ≠ 0`:
`freeLatticeGreen δ m z ≤ (freeGreenExpConst / (m * max |δ * z.1| |δ * z.2|)) * exp (-(m / 8) * (δ * (|z.1| + |z.2|)))`. -/
theorem freeLatticeGreen_exp_le {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hmδ : m * δ ≤ 1)
    {z : ℤ × ℤ} (hz : z ≠ 0) :
    freeLatticeGreen δ m z ≤
      (freeGreenExpConst / (m * max |δ * (z.1 : ℝ)| |δ * (z.2 : ℝ)|)) *
        Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|))) := by
  let η : ℝ := m * δ / 4
  have hη0 : 0 ≤ η := by positivity
  have hη1 : 2 * η ≤ 1 := by dsimp only [η]; linarith
  let d : ℝ := max |δ * (z.1 : ℝ)| |δ * (z.2 : ℝ)|
  have hd_pos : 0 < d := by
    by_cases h1 : z.1 ≠ 0
    · exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr h1))) (le_max_left _ _)
    · push Not at h1
      have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
      exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr h2))) (le_max_right _ _)
  let A : ℝ := 8 * heatGaussConst * Real.sqrt (heatGaussConst * heatIbpConst)
  have hA_nn : 0 ≤ A := by have := heatGaussConst_pos; have := heatIbpConst_pos; positivity
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 ≤
        (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) *
          ((Real.sqrt t)⁻¹ * Real.exp (-(m ^ 2 / 2) * t)) := fun t ht => by
    have ht0 : 0 < t := ht
    have hpair : ∀ (a b : ℤ), a ≠ 0 → d = |δ * (a : ℝ)| →
        latticeHeat1D δ t a * latticeHeat1D δ t b ≤
          (A / d) * (Real.sqrt t)⁻¹ * Real.exp (-(m / 8) * (δ * (|(a : ℝ)| + |(b : ℝ)|)) + (3 / 8) * m ^ 2 * t) := fun a b ha hda => by
      have h1 := latticeHeat1D_geom_exp_le hδ ht0 hη0 hη1 ha
      have h2 := latticeHeat1D_exp_le hδ ht0 hη0 hη1 b
      have hmul := mul_le_mul h1 h2 (latticeHeat1D_nonneg hδ ht0.le b) (by have := heatGaussConst_pos; positivity)
      rw [← hda] at hmul
      refine hmul.trans ?_
      have hcomb_eq : (2 * Real.sqrt (heatGaussConst * heatIbpConst) / d) *
            Real.exp (-(η / 2) * |(a : ℝ)| + 2 * t * δ⁻¹ ^ 2 * η ^ 2) *
          ((4 * heatGaussConst / Real.sqrt t) * Real.exp (-η * |(b : ℝ)| + 4 * t * δ⁻¹ ^ 2 * η ^ 2)) =
          (A / d) * (Real.sqrt t)⁻¹ *
            Real.exp (-(η / 2) * |(a : ℝ)| - η * |(b : ℝ)| + 6 * t * δ⁻¹ ^ 2 * η ^ 2) := by
        dsimp only [A]; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1
        · field_simp [hd_pos.ne', (Real.sqrt_pos.mpr ht0).ne']; ring
        · congr 1; ring
      rw [hcomb_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h6 : 6 * t * δ⁻¹ ^ 2 * η ^ 2 = (3 / 8) * m ^ 2 * t := by dsimp only [η]; field_simp [hδ.ne']; ring
      have ha_eq : -(η / 2) * |(a : ℝ)| = -(m / 8) * (δ * |(a : ℝ)|) := by dsimp only [η]; ring
      have hb_le : -η * |(b : ℝ)| ≤ -(m / 8) * (δ * |(b : ℝ)|) := by
        dsimp only [η]; nlinarith [mul_nonneg hδ.le (abs_nonneg (b : ℝ))]
      linarith
    have hprod : latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 ≤
        (A / d) * (Real.sqrt t)⁻¹ * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) + (3 / 8) * m ^ 2 * t) := by
      rcases le_total |δ * (z.2 : ℝ)| |δ * (z.1 : ℝ)| with h | h
      · have hd1 : d = |δ * (z.1 : ℝ)| := max_eq_left h
        have hz1 : z.1 ≠ 0 := fun h0 => by rw [h0, Int.cast_zero, mul_zero, abs_zero] at hd1; linarith
        exact hpair z.1 z.2 hz1 hd1
      · have hd2 : d = |δ * (z.2 : ℝ)| := max_eq_right h
        have hz2 : z.2 ≠ 0 := fun h0 => by rw [h0, Int.cast_zero, mul_zero, abs_zero] at hd2; linarith
        rw [mul_comm, add_comm |(z.1 : ℝ)| |(z.2 : ℝ)|]; exact hpair z.2 z.1 hz2 hd2
    calc Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2
        = Real.exp (-(m ^ 2) * t) * (latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2) := by ring
      _ ≤ Real.exp (-(m ^ 2) * t) * ((A / d) * (Real.sqrt t)⁻¹ *
            Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) + (3 / 8) * m ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) *
            ((Real.sqrt t)⁻¹ * Real.exp (-(5 / 8) * m ^ 2 * t)) := by
          rw [mul_left_comm, ← Real.exp_add]
          have hsplit : -(m ^ 2) * t + (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) + 3 / 8 * m ^ 2 * t) =
              -(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) + -(5 / 8) * m ^ 2 * t := by ring
          rw [hsplit, Real.exp_add]; ring
      _ ≤ (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) *
            ((Real.sqrt t)⁻¹ * Real.exp (-(m ^ 2 / 2) * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [sq_pos_of_pos hm, ht0])) (by positivity)) (by positivity)
  have hint_g := integral_Ioi_inv_sqrt_exp_neg_mul_le (a := m ^ 2 / 2) (by positivity)
  rw [freeLatticeGreen_eq_integral_heat1D hδ hm z]
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2
      ≤ ∫ t in Set.Ioi (0 : ℝ), (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) *
          ((Real.sqrt t)⁻¹ * Real.exp (-(m ^ 2 / 2) * t)) :=
        setIntegral_mono_on (integrableOn_latticeHeatProd hδ hm z) (hint_g.1.const_mul _) measurableSet_Ioi hpt
    _ = (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) *
          ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ * Real.exp (-(m ^ 2 / 2) * t) := integral_const_mul _ _
    _ ≤ (A / d * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)))) * (3 / Real.sqrt (m ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hint_g.2 (by positivity)
    _ = (freeGreenExpConst / (m * d)) * Real.exp (-(m / 8) * (δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|))) := by
        have hrt : Real.sqrt (m ^ 2 / 2) = m / Real.sqrt 2 := by
          rw [Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
        rw [hrt]; dsimp only [freeGreenExpConst, A]
        field_simp [hm.ne', hd_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        ring

end

end SymmetryPhysics.QFT2D.Phi42D
