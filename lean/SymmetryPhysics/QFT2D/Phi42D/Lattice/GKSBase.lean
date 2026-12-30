/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ferromagnetic Lattice/Cutoff Measures, `φ⁴` Single-Site Distributions, and GKS-I Inequality

Provides the foundational definitions and integrability infrastructure for finite-dimensional
ferromagnetic spin/field measures of the form
`dμ_J(x) = Z_J⁻¹ exp (∑_{i, j} J_{i j} x_i x_j) ∏_i dν_i(x_i)`
on `ι → ℝ` (`Fintype ι`), where each `ν_i` is an even probability measure on `ℝ` satisfying a
super-quadratic exponential integrability condition relative to `J` (in particular, every `φ⁴`
single-site distribution `dν_i(t) ∝ exp (-λ_i t⁴ - a_i t²) dt` with `λ_i > 0`).

Main results:
1. **Single-site `φ⁴` probability measures (`phi4SiteMeasure`):** proves probability normalization,
   parity invariance `(phi4SiteMeasure a lam).map Neg.neg = phi4SiteMeasure a lam`, and
   exponential-quadratic integrability `∀ c : ℝ, Integrable (fun t => exp (c * t²))`.
2. **Product-measure domination and Boltzmann normalization (`ferroPartition_pos`,
   `isProbabilityMeasure_ferroMeasure`, `integral_ferroMeasure_eq`):** establishes integrability of
   arbitrary polynomial moments against `exp (∑ J_{i j} x_i x_j)`.
3. **Griffiths–Kelly–Sherman First Inequality (`gks1_nonneg`):** for every ferromagnetic coupling
   `J ≥ 0`, every family of even single-site probability measures `ν` satisfying `FerroIntegrable ν J`,
   and every multi-index `α : ι → ℕ`, `0 ≤ ∫ x, monomial α x ∂(ferroMeasure ν J)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Core Definitions -/

/-- Multi-index monomial `x^α = ∏ i, (x i)^(α i)` on `ι → ℝ`. -/
def monomial {ι : Type*} [Fintype ι] (α : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i : ι, (x i) ^ (α i)

/-- Pairwise ferromagnetic interaction energy `∑ i, ∑ j, J i j * x i * x j`. -/
def pairEnergy {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, J i j * x i * x j

/-- Unnormalized Boltzmann interaction factor `exp (∑ i, ∑ j, J i j * x i * x j)`. -/
def ferroWeight {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (pairEnergy J x)

/-- Effective quadratic growth coefficient at site `i` from the interaction matrix `J`. -/
def couplingRowSum {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j : ι, (|J i j| + |J j i|)) / 2

/-- Sub-Gaussian / super-quadratic integrability condition ensuring `exp (∑ |J_{i j}| |x_i| |x_j|)`
and all polynomial moments are integrable against `Measure.pi ν`. -/
def FerroIntegrable {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) (J : ι → ι → ℝ) : Prop :=
  ∀ i : ι, ∃ c : ℝ, couplingRowSum J i < c ∧
    Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (ν i)

/-- Partition function `Z_J = ∫ exp (pairEnergy J x) d(Measure.pi ν)`. -/
def ferroPartition {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) (J : ι → ι → ℝ) : ℝ :=
  ∫ x : ι → ℝ, ferroWeight J x ∂(Measure.pi ν)

/-- Unnormalized ferromagnetic expectation `∫ f(x) exp (pairEnergy J x) d(Measure.pi ν)`. -/
def ferroUnnormExpect {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) (J : ι → ι → ℝ)
    (f : (ι → ℝ) → ℝ) : ℝ :=
  ∫ x : ι → ℝ, f x * ferroWeight J x ∂(Measure.pi ν)

/-- Normalized ferromagnetic probability measure `dμ_J = Z_J⁻¹ exp (pairEnergy J x) d(Measure.pi ν)`. -/
def ferroMeasure {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) (J : ι → ι → ℝ) : Measure (ι → ℝ) :=
  (ENNReal.ofReal (ferroPartition ν J)⁻¹) •
    (Measure.pi ν).withDensity (fun x => ENNReal.ofReal (ferroWeight J x))

/-- Multi-index Schwinger moment `⟨x^α⟩_J = ∫ x^α dμ_J`. -/
def ferroMoment {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) (J : ι → ι → ℝ) (α : ι → ℕ) : ℝ :=
  ∫ x : ι → ℝ, monomial α x ∂(ferroMeasure ν J)

/-! ### 2. Basic Algebraic and Measurability Properties -/

@[simp] theorem monomial_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    monomial (0 : ι → ℕ) x = 1 := by
  simp [monomial]

theorem monomial_add {ι : Type*} [Fintype ι] (α β : ι → ℕ) (x : ι → ℝ) :
    monomial (α + β) x = monomial α x * monomial β x := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    monomial (Pi.single i 1) x = x i := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem monomial_mul_coord_mul_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (i j : ι) (x : ι → ℝ) :
    monomial α x * (x i * x j) = monomial (α + Pi.single i 1 + Pi.single j 1) x := by
  rw [monomial_add, monomial_add, monomial_single_one, monomial_single_one, mul_assoc]

theorem continuous_monomial {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    Continuous (monomial α) := by
  unfold monomial
  exact continuous_finsetProd Finset.univ fun i _ => (continuous_apply i).pow (α i)

theorem measurable_monomial {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    Measurable (monomial α) :=
  (continuous_monomial α).measurable

theorem continuous_pairEnergy {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    Continuous (pairEnergy J) := by
  unfold pairEnergy
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

theorem measurable_pairEnergy {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    Measurable (pairEnergy J) :=
  (continuous_pairEnergy J).measurable

theorem ferroWeight_pos {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (x : ι → ℝ) :
    0 < ferroWeight J x :=
  Real.exp_pos _

theorem continuous_ferroWeight {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    Continuous (ferroWeight J) :=
  Real.continuous_exp.comp (continuous_pairEnergy J)

theorem measurable_ferroWeight {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    Measurable (ferroWeight J) :=
  (continuous_ferroWeight J).measurable

theorem couplingRowSum_nonneg {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (i : ι) :
    0 ≤ couplingRowSum J i := by
  unfold couplingRowSum
  exact div_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)

theorem ferroIntegrable_of_all_exp_sq {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} (h : ∀ i (c : ℝ), Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (ν i))
    (J : ι → ι → ℝ) : FerroIntegrable ν J :=
  fun i => ⟨couplingRowSum J i + 1, by linarith, h i _⟩

theorem ferroIntegrable_mono {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    {J₀ J₁ : ι → ι → ℝ} (hle : ∀ i j, |J₀ i j| ≤ |J₁ i j|) (h₁ : FerroIntegrable ν J₁) :
    FerroIntegrable ν J₀ := by
  intro i
  obtain ⟨c, hc, hint⟩ := h₁ i
  refine ⟨c, lt_of_le_of_lt ?_ hc, hint⟩
  unfold couplingRowSum
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => add_le_add (hle i j) (hle j i)) (by norm_num)

/-! ### 3. Elementary Domination Bounds and Product-Measure Integrability -/

theorem abs_pow_le_const_mul_exp_sq {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ k ≤ C * Real.exp (ε * t ^ 2) := by
  refine ⟨(k.factorial : ℝ) * Real.exp (1 / (4 * ε)), by positivity, fun t => ?_⟩
  have hpow : |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg t) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle := Finset.single_le_sum (f := fun i => |t| ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [mul_comm]; exact (div_le_iff₀ hkf).mp (hle.trans hsum)
  have habs_sq : |t| ≤ ε * t ^ 2 + 1 / (4 * ε) := by
    have h4 : 0 < 4 * ε := by positivity
    have hsq : 0 ≤ (2 * ε * |t| - 1) ^ 2 := sq_nonneg _
    have hexp : (2 * ε * |t| - 1) ^ 2 = 4 * ε * (ε * t ^ 2) - 4 * ε * |t| + 1 := by
      have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
      linear_combination (4 * ε ^ 2) * ht2
    have hmul : |t| * (4 * ε) ≤ 4 * ε * (ε * t ^ 2) + 1 := by linarith
    have hdiv : |t| ≤ (4 * ε * (ε * t ^ 2) + 1) / (4 * ε) := (le_div_iff₀ h4).mpr hmul
    have hsimp : (4 * ε * (ε * t ^ 2) + 1) / (4 * ε) = ε * t ^ 2 + 1 / (4 * ε) := by
      field_simp [hε.ne']
    linarith
  calc |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := hpow
    _ ≤ (k.factorial : ℝ) * Real.exp (1 / (4 * ε) + ε * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (k.factorial : ℝ) * Real.exp (1 / (4 * ε)) * Real.exp (ε * t ^ 2) := by
        rw [Real.exp_add, mul_assoc]

theorem integrable_abs_pow_mul_exp_sq {μ : Measure ℝ} {c c' : ℝ} (hcc : c' < c)
    (hμ : Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) μ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (c' * t ^ 2)) μ := by
  obtain ⟨C, _, hC⟩ := abs_pow_le_const_mul_exp_sq (sub_pos.mpr hcc) k
  refine (hμ.const_mul C).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  calc |t| ^ k * Real.exp (c' * t ^ 2)
      ≤ C * Real.exp ((c - c') * t ^ 2) * Real.exp (c' * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le
    _ = C * Real.exp (c * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem integrable_pow_of_integrable_exp_sq {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) μ) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k) μ := by
  have habs := integrable_abs_pow_mul_exp_sq hc hμ k
  refine habs.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp [Real.norm_eq_abs]

theorem abs_pairEnergy_sum_le {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (x : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, |J i j| * |x i| * |x j| ≤ ∑ i : ι, couplingRowSum J i * (x i) ^ 2 := by
  have h1 : ∀ i j : ι, |J i j| * |x i| * |x j| ≤
      |J i j| * (x i) ^ 2 / 2 + |J i j| * (x j) ^ 2 / 2 := fun i j => by
    have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
    have hexp : (|x i| - |x j|) ^ 2 = (x i) ^ 2 - 2 * (|x i| * |x j|) + (x j) ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]; ring
    have h2 : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (J i j))
    linarith
  calc ∑ i : ι, ∑ j : ι, |J i j| * |x i| * |x j|
      ≤ ∑ i : ι, ∑ j : ι, (|J i j| * (x i) ^ 2 / 2 + |J i j| * (x j) ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i : ι, ∑ j : ι, |J i j| * (x i) ^ 2 / 2) +
        (∑ i : ι, ∑ j : ι, |J i j| * (x j) ^ 2 / 2) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : ι, ∑ j : ι, |J i j| * (x i) ^ 2 / 2) +
        (∑ i : ι, ∑ j : ι, |J j i| * (x i) ^ 2 / 2) := by
        congr 1; exact Finset.sum_comm
    _ = ∑ i : ι, couplingRowSum J i * (x i) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, couplingRowSum, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring

theorem abs_pairEnergy_le {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (x : ι → ℝ) :
    |pairEnergy J x| ≤ ∑ i : ι, couplingRowSum J i * (x i) ^ 2 := by
  refine le_trans ?_ (abs_pairEnergy_sum_le J x)
  unfold pairEnergy
  calc |∑ i : ι, ∑ j : ι, J i j * x i * x j|
      ≤ ∑ i : ι, |∑ j : ι, J i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |J i j * x i * x j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, ∑ j : ι, |J i j| * |x i| * |x j| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_mul]

theorem integrable_monomial_mul_exp_rowSum {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (α : ι → ℕ) :
    Integrable (fun x : ι → ℝ => |monomial α x| * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2))
      (Measure.pi ν) := by
  have heq : (fun x : ι → ℝ => |monomial α x| * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2)) =
      fun x => ∏ i : ι, (|x i| ^ (α i) * Real.exp (couplingRowSum J i * (x i) ^ 2)) := by
    ext x
    rw [monomial, Finset.abs_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [abs_pow]
  rw [heq]
  exact Integrable.fintype_prod fun i => by
    obtain ⟨c, hc, hint⟩ := hν i
    exact integrable_abs_pow_mul_exp_sq hc hint (α i)

theorem integrable_monomial_mul_ferroWeight {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (α : ι → ℕ) :
    Integrable (fun x : ι → ℝ => monomial α x * ferroWeight J x) (Measure.pi ν) := by
  refine (integrable_monomial_mul_exp_rowSum hν α).mono'
    ((continuous_monomial α).mul (continuous_ferroWeight J)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, ferroWeight, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_pairEnergy_le J x))) (abs_nonneg _)

theorem integrable_ferroWeight {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) :
    Integrable (ferroWeight J) (Measure.pi ν) := by
  simpa only [monomial_zero, one_mul] using integrable_monomial_mul_ferroWeight hν 0

theorem integrable_monomial_mul_pairEnergy_pow {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (α : ι → ℕ) (n : ℕ) :
    Integrable (fun x : ι → ℝ => monomial α x * (pairEnergy J x) ^ n) (Measure.pi ν) := by
  refine ((integrable_monomial_mul_exp_rowSum hν α).const_mul (n.factorial : ℝ)).mono'
    ((continuous_monomial α).mul ((continuous_pairEnergy J).pow n)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : |pairEnergy J x| ^ n ≤ (n.factorial : ℝ) * Real.exp |pairEnergy J x| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (pairEnergy J x)) (n + 1)
    have hle := Finset.single_le_sum (f := fun i => |pairEnergy J x| ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [mul_comm]; exact (div_le_iff₀ hnf).mp (hle.trans hsum)
  calc |monomial α x| * |pairEnergy J x| ^ n
      ≤ |monomial α x| * ((n.factorial : ℝ) * Real.exp |pairEnergy J x|) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ ≤ |monomial α x| * ((n.factorial : ℝ) * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_pairEnergy_le J x)) (by positivity))
          (abs_nonneg _)
    _ = (n.factorial : ℝ) * (|monomial α x| * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2)) := by ring

theorem ferroPartition_pos {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) : 0 < ferroPartition ν J := by
  rw [ferroPartition, integral_pos_iff_support_of_nonneg (fun x => (ferroWeight_pos J x).le)
    (integrable_ferroWeight hν)]
  have hsup : Function.support (ferroWeight J) = Set.univ :=
    Set.eq_univ_of_forall fun x => (ferroWeight_pos J x).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

theorem isProbabilityMeasure_ferroMeasure {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) : IsProbabilityMeasure (ferroMeasure ν J) := by
  constructor
  rw [ferroMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ferroWeight hν)
      (Eventually.of_forall fun x => (ferroWeight_pos J x).le)]
  have hZ := ferroPartition_pos hν
  rw [← ferroPartition, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem integral_ferroMeasure_eq {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (f : (ι → ℝ) → ℝ) :
    ∫ x : ι → ℝ, f x ∂(ferroMeasure ν J) =
      (ferroPartition ν J)⁻¹ * ∫ x : ι → ℝ, f x * ferroWeight J x ∂(Measure.pi ν) := by
  have hfm : Measurable (fun x => ENNReal.ofReal (ferroWeight J x)) :=
    ENNReal.measurable_ofReal.comp (measurable_ferroWeight J)
  rw [ferroMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (ferroPartition_pos hν).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (ferroWeight_pos J x).le, smul_eq_mul, mul_comm]

/-! ### 4. Single-Site `φ⁴` Probability Measures -/

/-- Unnormalized single-site `φ⁴` density `exp (-lam * t⁴ - a * t²)` on `ℝ`. -/
def phi4SiteDensity (a lam : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lam * t ^ 4 - a * t ^ 2)

/-- Single-site `φ⁴` partition function `∫ exp (-lam * t⁴ - a * t²) dt`. -/
def phi4SitePartition (a lam : ℝ) : ℝ :=
  ∫ t : ℝ, phi4SiteDensity a lam t

/-- Single-site `φ⁴` probability measure `Z⁻¹ exp (-lam * t⁴ - a * t²) dt` on `ℝ`. -/
def phi4SiteMeasure (a lam : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (phi4SitePartition a lam)⁻¹) •
    volume.withDensity (fun t => ENNReal.ofReal (phi4SiteDensity a lam t))

theorem phi4SiteDensity_pos (a lam t : ℝ) : 0 < phi4SiteDensity a lam t :=
  Real.exp_pos _

theorem integrable_exp_quartic_add_sq {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-lam * t ^ 4 + b * t ^ 2)) volume := by
  let M : ℝ := (b + 1) ^ 2 / (4 * lam)
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp M)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ lam * (t ^ 2 - (b + 1) / (2 * lam)) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  have hexp : lam * (t ^ 2 - (b + 1) / (2 * lam)) ^ 2 =
      lam * t ^ 4 - (b + 1) * t ^ 2 + M := by
    dsimp only [M]; field_simp [hlam.ne']; ring
  linarith

theorem integrable_phi4SiteDensity (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (phi4SiteDensity a lam) volume := by
  refine (integrable_exp_quartic_add_sq hlam (-a)).congr (Eventually.of_forall fun t => ?_)
  simp only [phi4SiteDensity]; congr 1; ring

theorem phi4SitePartition_pos (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < phi4SitePartition a lam := by
  rw [phi4SitePartition, integral_pos_iff_support_of_nonneg (fun t => (phi4SiteDensity_pos a lam t).le)
    (integrable_phi4SiteDensity a hlam)]
  have hsup : Function.support (phi4SiteDensity a lam) = Set.univ :=
    Set.eq_univ_of_forall fun t => (phi4SiteDensity_pos a lam t).ne'
  rw [hsup, Real.volume_univ]; exact ENNReal.zero_lt_top

theorem isProbabilityMeasure_phi4SiteMeasure (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (phi4SiteMeasure a lam) := by
  constructor
  rw [phi4SiteMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_phi4SiteDensity a hlam)
      (Eventually.of_forall fun t => (phi4SiteDensity_pos a lam t).le)]
  have hZ := phi4SitePartition_pos a hlam
  rw [← phi4SitePartition, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem integral_phi4SiteMeasure_eq (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℝ) :
    ∫ t : ℝ, g t ∂(phi4SiteMeasure a lam) =
      (phi4SitePartition a lam)⁻¹ * ∫ t : ℝ, phi4SiteDensity a lam t * g t := by
  have hfm : Measurable (fun t => ENNReal.ofReal (phi4SiteDensity a lam t)) :=
    ENNReal.measurable_ofReal.comp (by unfold phi4SiteDensity; fun_prop : Continuous _).measurable
  rw [phi4SiteMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (phi4SitePartition_pos a hlam).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (phi4SiteDensity_pos a lam t).le, smul_eq_mul]

theorem phi4SiteDensity_neg (a lam t : ℝ) :
    phi4SiteDensity a lam (-t) = phi4SiteDensity a lam t := by
  unfold phi4SiteDensity; congr 1; ring

theorem phi4SiteMeasure_even (a : ℝ) {lam : ℝ} (_hlam : 0 < lam) :
    (phi4SiteMeasure a lam).map Neg.neg = phi4SiteMeasure a lam := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, phi4SiteMeasure, Measure.smul_apply, Measure.smul_apply,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  congr 1
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
  have hlint := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t => ENNReal.ofReal (phi4SiteDensity a lam t)) s
  simpa only [Function.comp_def, MeasurableEquiv.neg_apply, phi4SiteDensity_neg] using hlint

theorem phi4SiteMeasure_integrable_exp_sq (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (phi4SiteMeasure a lam) := by
  have hfm : Measurable (fun t => ENNReal.ofReal (phi4SiteDensity a lam t)) :=
    ENNReal.measurable_ofReal.comp (by unfold phi4SiteDensity; fun_prop : Continuous _).measurable
  have hne0 : ENNReal.ofReal (phi4SitePartition a lam)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (phi4SitePartition_pos a hlam))).ne'
  rw [phi4SiteMeasure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top]
  rw [integrable_withDensity_iff hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_exp_quartic_add_sq hlam (c - a)).congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (phi4SiteDensity_pos a lam t).le, phi4SiteDensity, ← Real.exp_add]
  congr 1; ring

theorem ferroIntegrable_phi4 {ι : Type*} [Fintype ι] (a lam : ι → ℝ) (hlam : ∀ i, 0 < lam i)
    (J : ι → ι → ℝ) :
    FerroIntegrable (fun i => phi4SiteMeasure (a i) (lam i)) J :=
  ferroIntegrable_of_all_exp_sq (fun i c => phi4SiteMeasure_integrable_exp_sq (a i) (hlam i) c) J

/-! ### 5. Even-Measure Moments and GKS-I Inequality -/

theorem even_measure_integral_pow_eq_zero_of_odd {μ : Measure ℝ} (heven : μ.map Neg.neg = μ)
    {k : ℕ} (hk : Odd k) : ∫ t : ℝ, t ^ k ∂μ = 0 := by
  have h := integral_map (measurable_neg.aemeasurable (μ := μ))
    ((continuous_pow k).aestronglyMeasurable (μ := μ.map Neg.neg))
  rw [heven] at h
  have hneg : ∫ t : ℝ, (-t) ^ k ∂μ = -(∫ t : ℝ, t ^ k ∂μ) := by
    have hpow : (fun t : ℝ => (-t) ^ k) = fun t => -(t ^ k) := funext fun t => hk.neg_pow t
    rw [hpow, integral_neg]
  linarith

theorem even_measure_integral_pow_nonneg {μ : Measure ℝ} (heven : μ.map Neg.neg = μ) (k : ℕ) :
    0 ≤ ∫ t : ℝ, t ^ k ∂μ := by
  rcases Nat.even_or_odd k with hev | hodd
  · exact integral_nonneg fun t => hev.pow_nonneg t
  · rw [even_measure_integral_pow_eq_zero_of_odd heven hodd]

theorem integral_monomial_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i) (α : ι → ℕ) :
    0 ≤ ∫ x : ι → ℝ, monomial α x ∂(Measure.pi ν) := by
  unfold monomial
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun i t => t ^ (α i))]
  exact Finset.prod_nonneg fun i _ => even_measure_integral_pow_nonneg (hν_even i) (α i)

theorem integral_monomial_mul_pairEnergy_pow_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J) :
    ∀ (n : ℕ) (α : ι → ℕ), 0 ≤ ∫ x : ι → ℝ, monomial α x * (pairEnergy J x) ^ n ∂(Measure.pi ν) := by
  classical
  intro n
  induction n with
  | zero =>
      intro α
      simpa only [pow_zero, mul_one] using integral_monomial_nonneg hν_even α
  | succ n ih =>
      intro α
      have hexp : (fun x : ι → ℝ => monomial α x * (pairEnergy J x) ^ (n + 1)) =
          fun x => ∑ i : ι, ∑ j : ι,
            J i j * (monomial (α + Pi.single i 1 + Pi.single j 1) x * (pairEnergy J x) ^ n) := by
        ext x
        rw [pow_succ', ← mul_assoc]
        unfold pairEnergy
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← monomial_mul_coord_mul_coord α i j x]; ring
      rw [hexp, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ =>
          (integrable_monomial_mul_pairEnergy_pow hν_int _ n).const_mul (J i j)]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [integral_finsetSum _ fun j _ =>
        (integrable_monomial_mul_pairEnergy_pow hν_int _ n).const_mul (J i j)]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [integral_const_mul]
      exact mul_nonneg (hJ i j) (ih (α + Pi.single i 1 + Pi.single j 1))

theorem tendsto_sum_range_div_factorial_exp (z : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℝ)) atTop (nhds (Real.exp z)) := by
  have hc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (z : ℂ) ^ n / (n.factorial : ℂ))
      atTop (nhds (Complex.exp z)) := by
    simpa only [Complex.exp, Complex.exp'] using CauSeq.tendsto_limit (Complex.exp' (z : ℂ))
  have hr : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (z : ℂ) ^ n / (n.factorial : ℂ)).re)
      atTop (nhds (Complex.exp z).re) :=
    (Complex.continuous_re.tendsto (Complex.exp z)).comp hc
  rw [← Complex.ofReal_exp, Complex.ofReal_re] at hr
  refine hr.congr fun N => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Unnormalized GKS-I Inequality:** for ferromagnetic couplings `J ≥ 0` and even single-site
measures `ν` satisfying `FerroIntegrable ν J`, every unnormalized monomial moment is nonnegative. -/
theorem gks1_unnorm_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (α : ι → ℕ) :
    0 ≤ ferroUnnormExpect ν J (monomial α) := by
  let F : ℕ → (ι → ℝ) → ℝ := fun N x =>
    monomial α x * ∑ n ∈ Finset.range N, (pairEnergy J x) ^ n / (n.factorial : ℝ)
  have hF_lim : Tendsto (fun N => ∫ x, F N x ∂(Measure.pi ν)) atTop
      (nhds (∫ x, monomial α x * ferroWeight J x ∂(Measure.pi ν))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |monomial α x| * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2))
      (fun N => ((continuous_monomial α).mul (continuous_finsetSum _ fun n _ =>
        ((continuous_pairEnergy J).pow n).div_const _)).aestronglyMeasurable)
      (integrable_monomial_mul_exp_rowSum hν_int α)
      (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (tendsto_sum_range_div_factorial_exp (pairEnergy J x)).const_mul _)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_le : |∑ n ∈ Finset.range N, (pairEnergy J x) ^ n / (n.factorial : ℝ)| ≤
        Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2) := by
      calc |∑ n ∈ Finset.range N, (pairEnergy J x) ^ n / (n.factorial : ℝ)|
          ≤ ∑ n ∈ Finset.range N, |(pairEnergy J x) ^ n / (n.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range N, |pairEnergy J x| ^ n / (n.factorial : ℝ) :=
            Finset.sum_congr rfl fun n _ => by
              rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
        _ ≤ Real.exp |pairEnergy J x| := Real.sum_le_exp_of_nonneg (abs_nonneg _) N
        _ ≤ Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2) :=
            Real.exp_le_exp.mpr (abs_pairEnergy_le J x)
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  have hF_nn : ∀ N : ℕ, 0 ≤ ∫ x, F N x ∂(Measure.pi ν) := fun N => by
    have hrew : (fun x => F N x) = fun x =>
        ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹ * (monomial α x * (pairEnergy J x) ^ n)) := by
      ext x; dsimp only [F]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, integral_finsetSum _ fun n _ =>
      (integrable_monomial_mul_pairEnergy_pow hν_int α n).const_mul _]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (integral_monomial_mul_pairEnergy_pow_nonneg hν_even hJ hν_int n α)
  exact ge_of_tendsto hF_lim (Eventually.of_forall hF_nn)

/-- **Griffiths–Kelly–Sherman First Inequality (`gks1_nonneg`):**
for any finite index set `ι`, ferromagnetic couplings `J i j ≥ 0`, even single-site probability
measures `ν_i` satisfying `FerroIntegrable ν J`, and every multi-index `α : ι → ℕ`,
`0 ≤ ∫ x, monomial α x ∂(ferroMeasure ν J)`. -/
theorem gks1_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (α : ι → ℕ) :
    0 ≤ ferroMoment ν J α := by
  rw [ferroMoment, integral_ferroMeasure_eq hν_int]
  exact mul_nonneg (inv_nonneg.mpr (ferroPartition_pos hν_int).le)
    (gks1_unnorm_nonneg hν_even hJ hν_int α)

end

end SymmetryPhysics.QFT2D.Phi42D
