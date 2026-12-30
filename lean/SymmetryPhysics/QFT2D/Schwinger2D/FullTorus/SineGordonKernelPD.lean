/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerSineGordonUV
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerCauchyDet

/-!
# Positive-Definite Kernel Algebra & 2D Gaussian Semigroup for Subcritical Sine-Gordon

Establishes the positive-definite kernel toolkit and exact 1D/2D Euclidean Gaussian convolution
semigroup used to construct the uniform dominating covariance for 2D subcritical (`β² < 4π`)
sine-Gordon stability on `T²`:

1. **Positive-Definite Kernel Algebra (`quarterSquare`, `IsPDOn`):** closure under rank-1
   products, nonnegative constants, sums, nonnegative scaling, convergent series, and integrals;
   separable Gaussian products (`isPDOn_sep_gauss`); and Fourier tail domination
   `unitGreenHeat m δ - heatCov m δ N ≥_PD 0` (`isPDOn_unitGreenHeat_sub_heatCov`).
2. **1D/2D Euclidean Heat Kernel Semigroup (`gauss1D`, `gauss2D`, `integral_gauss1D_mul_sub`,
   `integral_gauss2D_mul_sub`):** normalization, integrability, and exact convolution semigroup
   `gauss2D s * gauss2D t = gauss2D (s + t)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Positive-Definite Kernel Algebra on `quarterSquare = [-1/8, 1/8]²` -/

/-- Quarter-torus square `Q₀ = [-1/8, 1/8] × [-1/8, 1/8]`, of side length `1/4`. -/
def quarterSquare : Set (ℝ × ℝ) := Set.Icc (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Icc (-1 / 8 : ℝ) (1 / 8)

/-- Positive semidefiniteness of a real kernel `K : ℝ² × ℝ² → ℝ` on a subset `S ⊆ ℝ²`. -/
def IsPDOn (K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ (k : ℕ) (pts : Fin k → ℝ × ℝ) (c : Fin k → ℝ),
    (∀ i, pts i ∈ S) → 0 ≤ ∑ i : Fin k, ∑ j : Fin k, c i * c j * K (pts i) (pts j)

theorem IsPDOn.rankOne (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsPDOn (fun x y => f x * f y) S := by
  intro k pts c _
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (f (pts i) * f (pts j)) =
      (∑ i : Fin k, c i * f (pts i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; exact sq_nonneg _

theorem IsPDOn.const {a : ℝ} (ha : 0 ≤ a) (S : Set (ℝ × ℝ)) :
    IsPDOn (fun _ _ => a) S := by
  intro k pts c _
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * a = a * (∑ i : Fin k, c i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h]; exact mul_nonneg ha (sq_nonneg _)

theorem IsPDOn.add {K₁ K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)}
    (h₁ : IsPDOn K₁ S) (h₂ : IsPDOn K₂ S) :
    IsPDOn (fun x y => K₁ x y + K₂ x y) S := fun k pts c hS => by
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (K₁ (pts i) (pts j) + K₂ (pts i) (pts j)) =
      (∑ i : Fin k, ∑ j : Fin k, c i * c j * K₁ (pts i) (pts j)) +
      (∑ i : Fin k, ∑ j : Fin k, c i * c j * K₂ (pts i) (pts j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h]; exact add_nonneg (h₁ k pts c hS) (h₂ k pts c hS)

theorem IsPDOn.smul {K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)} {a : ℝ} (ha : 0 ≤ a)
    (hK : IsPDOn K S) :
    IsPDOn (fun x y => a * K x y) S := fun k pts c hS => by
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (a * K (pts i) (pts j)) =
      a * ∑ i : Fin k, ∑ j : Fin k, c i * c j * K (pts i) (pts j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h]; exact mul_nonneg ha (hK k pts c hS)

theorem IsPDOn.tsum {ι : Type*} {K : ι → (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)}
    (hK : ∀ n, IsPDOn (K n) S)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, Summable (fun n => K n x y)) :
    IsPDOn (fun x y => ∑' n, K n x y) S := fun k pts c hS => by
  have hs : ∀ i j : Fin k, Summable (fun n => c i * c j * K n (pts i) (pts j)) :=
    fun i j => (hsum (pts i) (hS i) (pts j) (hS j)).mul_left _
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (∑' n, K n (pts i) (pts j)) =
      ∑' n, ∑ i : Fin k, ∑ j : Fin k, c i * c j * K n (pts i) (pts j) := by
    simp_rw [← tsum_mul_left]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hs i j]
    refine Finset.sum_congr rfl fun i _ => (Summable.tsum_finsetSum fun j _ => hs i j).symm
  rw [h]; exact tsum_nonneg fun n => hK n k pts c hS

theorem IsPDOn.setIntegral {K : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)} {A : Set ℝ}
    (hA : MeasurableSet A) (hK : ∀ t ∈ A, IsPDOn (K t) S)
    (hint : ∀ x ∈ S, ∀ y ∈ S, IntegrableOn (fun t => K t x y) A volume) :
    IsPDOn (fun x y => ∫ t in A, K t x y) S := fun k pts c hS => by
  have hi : ∀ i j : Fin k, IntegrableOn (fun t => c i * c j * K t (pts i) (pts j)) A volume :=
    fun i j => (hint (pts i) (hS i) (pts j) (hS j)).const_mul _
  have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (∫ t in A, K t (pts i) (pts j)) =
      ∫ t in A, ∑ i : Fin k, ∑ j : Fin k, c i * c j * K t (pts i) (pts j) := by
    simp_rw [← integral_const_mul]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
  rw [h]; exact setIntegral_nonneg hA fun t ht => hK t ht k pts c hS

theorem IsPDOn.mono {K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S₁ S₂ : Set (ℝ × ℝ)}
    (hK : IsPDOn K S₂) (hsub : S₁ ⊆ S₂) : IsPDOn K S₁ :=
  fun k pts c hS => hK k pts c fun i => hsub (hS i)

theorem IsPDOn.congr {K₁ K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)}
    (hK : IsPDOn K₁ S) (heq : ∀ x ∈ S, ∀ y ∈ S, K₁ x y = K₂ x y) : IsPDOn K₂ S :=
  fun k pts c hS => by
    have h : ∑ i : Fin k, ∑ j : Fin k, c i * c j * K₂ (pts i) (pts j) =
        ∑ i : Fin k, ∑ j : Fin k, c i * c j * K₁ (pts i) (pts j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [heq _ (hS i) _ (hS j)]
    rw [h]; exact hK k pts c hS

private lemma exp_neg_sq_div_eq_tsum {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    Real.exp (-(u - v) ^ 2 / (4 * t)) =
      ∑' j : ℕ, ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) *
        (u ^ j * Real.exp (-u ^ 2 / (4 * t))) * (v ^ j * Real.exp (-v ^ 2 / (4 * t))) := by
  have h1 : -(u - v) ^ 2 / (4 * t) = (-u ^ 2 / (4 * t) + -v ^ 2 / (4 * t)) + u * v / (2 * t) := by
    field_simp [ht.ne']; ring
  have hexp3 : Real.exp (u * v / (2 * t)) = ∑' j : ℕ, (u * v / (2 * t)) ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [h1, Real.exp_add, Real.exp_add, hexp3, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [div_eq_mul_inv (u * v), mul_pow, mul_pow, div_eq_mul_inv]; ring

/-- Any separable product `K(x, y) = f₁(x₁) f₁(y₁) e^{-(x₁-y₁)²/(4t)} · f₂(x₂) f₂(y₂) e^{-(x₂-y₂)²/(4t)}`
is positive semidefinite on all of `ℝ²`. -/
theorem isPDOn_sep_gauss {t : ℝ} (ht : 0 < t) (f₁ f₂ : ℝ → ℝ) :
    IsPDOn (fun x y => (f₁ x.1 * f₁ y.1 * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
      (f₂ x.2 * f₂ y.2 * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)))) Set.univ := by
  let g : (ℝ → ℝ) → ℕ → ℝ → ℝ := fun f j u =>
    Real.sqrt ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) * (f u * u ^ j * Real.exp (-u ^ 2 / (4 * t)))
  have hg_mul : ∀ (f : ℝ → ℝ) (j : ℕ) (u v : ℝ),
      g f j u * g f j v = (f u * f v) *
        (((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) *
          (u ^ j * Real.exp (-u ^ 2 / (4 * t))) * (v ^ j * Real.exp (-v ^ 2 / (4 * t)))) := fun f j u v => by
    dsimp only [g]
    have hnn : 0 ≤ (j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j := by positivity
    calc Real.sqrt ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) * (f u * u ^ j * Real.exp (-u ^ 2 / (4 * t))) *
          (Real.sqrt ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) * (f v * v ^ j * Real.exp (-v ^ 2 / (4 * t))))
        = (Real.sqrt ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j) * Real.sqrt ((j.factorial : ℝ)⁻¹ * (2 * t)⁻¹ ^ j)) *
            ((f u * u ^ j * Real.exp (-u ^ 2 / (4 * t))) * (f v * v ^ j * Real.exp (-v ^ 2 / (4 * t)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hnn]; ring
  have hsum_abs : ∀ (f : ℝ → ℝ) (u v : ℝ), Summable (fun j : ℕ => |g f j u * g f j v|) := fun f u v => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
      ((Real.summable_pow_div_factorial (|u * v| / (2 * t))).mul_left
        (|f u * f v| * Real.exp (-u ^ 2 / (4 * t)) * Real.exp (-v ^ 2 / (4 * t))))
    simp only [hg_mul, abs_mul, abs_pow, abs_inv, Nat.abs_cast,
      abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (Real.exp_pos _), div_eq_mul_inv, mul_pow]
    ring_nf; exact le_rfl
  have hprod_sum : ∀ x y : ℝ × ℝ,
      Summable (fun p : ℕ × ℕ => (g f₁ p.1 x.1 * g f₂ p.2 x.2) * (g f₁ p.1 y.1 * g f₂ p.2 y.2)) := fun x y => by
    refine Summable.of_norm_bounded
      ((hsum_abs f₁ x.1 y.1).mul_of_nonneg (hsum_abs f₂ x.2 y.2) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
      fun p => ?_
    rw [Real.norm_eq_abs, show (g f₁ p.1 x.1 * g f₂ p.2 x.2) * (g f₁ p.1 y.1 * g f₂ p.2 y.2) =
      (g f₁ p.1 x.1 * g f₁ p.1 y.1) * (g f₂ p.2 x.2 * g f₂ p.2 y.2) by ring, abs_mul]
  have hpd := IsPDOn.tsum (fun p : ℕ × ℕ => IsPDOn.rankOne (fun x => g f₁ p.1 x.1 * g f₂ p.2 x.2) Set.univ)
    (fun x _ y _ => hprod_sum x y)
  refine hpd.congr fun x _ y _ => ?_
  have heq : ∀ (f : ℝ → ℝ) (u v : ℝ), ∑' j : ℕ, g f j u * g f j v =
      f u * f v * Real.exp (-(u - v) ^ 2 / (4 * t)) := fun f u v => by
    rw [exp_neg_sq_div_eq_tsum ht, ← tsum_mul_left]
    exact tsum_congr fun j => hg_mul f j u v
  rw [(hprod_sum x y).tsum_prod' fun j => (hprod_sum x y).prod_factor j]
  simp_rw [show ∀ j l, (g f₁ j x.1 * g f₂ l x.2) * (g f₁ j y.1 * g f₂ l y.2) =
    (g f₁ j x.1 * g f₁ j y.1) * (g f₂ l x.2 * g f₂ l y.2) by intros; ring,
    tsum_mul_left, tsum_mul_right, heq]

/-- The Fourier tail `unitGreenHeat m δ - heatCov m δ N` is positive semidefinite on all of `ℝ²`. -/
theorem isPDOn_unitGreenHeat_sub_heatCov {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (N : ℕ) :
    IsPDOn (fun x y => unitGreenHeat m δ x y - heatCov m δ N x y) Set.univ := by
  let g : (ℤ × ℤ) → ℝ := fun k => Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
  have hg_nn : ∀ k, 0 ≤ g k := fun k => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
  have hg_sum : Summable g := summable_exp_neg_mul_gffEig_inv hm hδ
  have hsum_full : ∀ x y : ℝ × ℝ, Summable (fun k : ℤ × ℤ => g k * fourierBasis2D k x * fourierBasis2D k y) :=
    fun x y => Summable.of_norm_bounded (hg_sum.mul_left 2) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn k)]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc g k * |fourierBasis2D k x| * |fourierBasis2D k y|
          ≤ g k * Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k x) (hg_nn k))
              (abs_fourierBasis2D_le k y) (abs_nonneg _) (mul_nonneg (hg_nn k) (Real.sqrt_nonneg _))
        _ = 2 * g k := by linear_combination g k * hsq
  have hpd := IsPDOn.tsum (ι := ↑(box2D N : Set (ℤ × ℤ))ᶜ)
    (fun k => (IsPDOn.rankOne (fourierBasis2D k.1) Set.univ).smul (hg_nn k.1))
    (fun x _ y _ => ((hsum_full x y).subtype _).congr fun k => by dsimp [Function.comp_def]; ring)
  refine hpd.congr fun x _ y _ => ?_
  rw [unitGreenHeat_eq_tsum_fourierBasis2D hm hδ x y]
  have hsplit := (hsum_full x y).sum_add_tsum_compl (s := box2D N)
  change ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1 * (fourierBasis2D k.1 x * fourierBasis2D k.1 y) = _
  have hrew : (fun k : ↑(box2D N : Set (ℤ × ℤ))ᶜ => g k.1 * (fourierBasis2D k.1 x * fourierBasis2D k.1 y)) =
      fun k => g k.1 * fourierBasis2D k.1 x * fourierBasis2D k.1 y := funext fun _ => by ring
  rw [hrew]; unfold heatCov; dsimp [g] at hsplit ⊢; linarith

/-! ### 2. 1D/2D Euclidean Gaussian Semigroup -/

/-- 1D Euclidean heat kernel `gauss1D t u = (4π t)^{-1/2} exp(-u² / (4 t))`. -/
def gauss1D (t u : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (4 * t))

/-- 2D Euclidean heat kernel `gauss2D t w = gauss1D t w.1 * gauss1D t w.2`. -/
def gauss2D (t : ℝ) (w : ℝ × ℝ) : ℝ :=
  gauss1D t w.1 * gauss1D t w.2

theorem gauss1D_nonneg (t u : ℝ) : 0 ≤ gauss1D t u := by unfold gauss1D; positivity
theorem gauss2D_nonneg (t : ℝ) (w : ℝ × ℝ) : 0 ≤ gauss2D t w :=
  mul_nonneg (gauss1D_nonneg t w.1) (gauss1D_nonneg t w.2)

theorem gauss2D_eq {t : ℝ} (ht : 0 < t) (w : ℝ × ℝ) :
    gauss2D t w = (4 * Real.pi * t)⁻¹ * Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / (4 * t)) := by
  unfold gauss2D gauss1D
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 2; ring

theorem gauss2D_le_inv {t : ℝ} (ht : 0 < t) (w : ℝ × ℝ) :
    gauss2D t w ≤ (4 * Real.pi * t)⁻¹ := by
  rw [gauss2D_eq ht]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]) (by positivity)))

theorem integrable_gauss1D {t : ℝ} (ht : 0 < t) : Integrable (gauss1D t) volume := by
  unfold gauss1D
  have hrew : (fun u : ℝ => (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (4 * t))) =
      fun u => (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(4 * t)⁻¹ * u ^ 2) :=
    funext fun u => by congr 2; ring
  rw [hrew]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem integrable_gauss2D {t : ℝ} (ht : 0 < t) : Integrable (gauss2D t) volume := by
  unfold gauss2D; rw [Measure.volume_eq_prod]
  exact (integrable_gauss1D ht).mul_prod (integrable_gauss1D ht)

theorem integrable_gauss2D_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ => gauss2D s w * gauss2D t (z - w)) volume := by
  refine ((integrable_gauss2D hs).const_mul (4 * Real.pi * t)⁻¹).mono'
    (by unfold gauss2D gauss1D; fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (gauss2D_le_inv ht (z - w)) (gauss2D_nonneg _ _)

theorem integral_gauss1D {t : ℝ} (ht : 0 < t) : ∫ u : ℝ, gauss1D t u = 1 := by
  unfold gauss1D
  rw [integral_const_mul,
    show (fun u : ℝ => Real.exp (-u ^ 2 / (4 * t))) = fun u => Real.exp (-(4 * t)⁻¹ * u ^ 2) from
      funext fun u => by congr 1; ring,
    integral_gaussian, div_inv_eq_mul, show Real.pi * (4 * t) = 4 * Real.pi * t by ring,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

theorem integral_gauss2D {t : ℝ} (ht : 0 < t) : ∫ w : ℝ × ℝ, gauss2D t w = 1 := by
  unfold gauss2D
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_gauss1D ht, mul_one]

/-- Exact 1D Gaussian convolution semigroup `gauss1D s * gauss1D t = gauss1D (s + t)`. -/
theorem integral_gauss1D_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    ∫ u : ℝ, gauss1D s u * gauss1D t (a - u) = gauss1D (s + t) a := by
  have hst : 0 < s + t := by linarith
  let b : ℝ := (s + t) / (4 * s * t)
  let c : ℝ := s * a / (s + t)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : ∀ u : ℝ, -u ^ 2 / (4 * s) + -(a - u) ^ 2 / (4 * t) =
      -a ^ 2 / (4 * (s + t)) + (-b * (u - c) ^ 2) := fun u => by
    dsimp [b, c]; field_simp [hs.ne', ht.ne', hst.ne']; ring
  have hrew : (fun u : ℝ => gauss1D s u * gauss1D t (a - u)) =
      fun u => ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-a ^ 2 / (4 * (s + t)))) * Real.exp (-b * (u - c) ^ 2) := funext fun u => by
    unfold gauss1D
    rw [mul_mul_mul_comm, ← Real.exp_add, hsq u, Real.exp_add]; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-b * u ^ 2)) c,
    integral_gaussian]
  unfold gauss1D
  have hpref : (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.sqrt (Real.pi / b) = (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ := by
    have h1 : Real.pi / b = ((4 * Real.pi * s) * (4 * Real.pi * t)) / (4 * Real.pi * (s + t)) := by
      dsimp [b]; field_simp [hs.ne', ht.ne', hst.ne', Real.pi_ne_zero]
    have hnum : Real.sqrt ((4 * Real.pi * s) * (4 * Real.pi * t)) =
        Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) := Real.sqrt_mul (by positivity) _
    rw [h1, Real.sqrt_div (by positivity), hnum]
    have hns : Real.sqrt (4 * Real.pi * s) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hnt : Real.sqrt (4 * Real.pi * t) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hnst : Real.sqrt (4 * Real.pi * (s + t)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hns, hnt, hnst]
  linear_combination Real.exp (-a ^ 2 / (4 * (s + t))) * hpref

/-- Exact 2D Gaussian convolution semigroup `gauss2D s * gauss2D t = gauss2D (s + t)`. -/
theorem integral_gauss2D_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : ℝ × ℝ) :
    ∫ w : ℝ × ℝ, gauss2D s w * gauss2D t (z - w) = gauss2D (s + t) z := by
  have hrew : (fun w : ℝ × ℝ => gauss2D s w * gauss2D t (z - w)) =
      fun w => (gauss1D s w.1 * gauss1D t (z.1 - w.1)) * (gauss1D s w.2 * gauss1D t (z.2 - w.2)) :=
    funext fun w => by unfold gauss2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [hrew, Measure.volume_eq_prod,
    integral_prod_mul (f := fun u => gauss1D s u * gauss1D t (z.1 - u))
      (g := fun v => gauss1D s v * gauss1D t (z.2 - v)),
    integral_gauss1D_mul_sub hs ht z.1, integral_gauss1D_mul_sub hs ht z.2]; rfl

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
