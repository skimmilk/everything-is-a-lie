/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterNeumannField

/-!
# `G₄` Phase Covariance and Uniform Single-Square Discrete Neumann `L²` Wick Tail Bound

Proves exact `G₄` phase covariance of `latExp (2 * M)` (`latExp_reflect2D`) and reduces the
uniform-in-`(M, m ≥ 1)` `L²` tail error of smeared single-square discrete Neumann Wick powers
`sqNeuWickSmeared` directly to `integral_latWickSmeared_sub_sq_le` on `T²_{2, 2M}`:

- `integral_sqNeuWickSmeared_sub_sq_le`:
  `E[(sqNeuWickSmeared m M K₂ n f - sqNeuWickSmeared m M K₁ n f)²] ≤`
  `4^(n + 1) * latWickConvConst 2 1 n * (δ² ∑_x (f x)²) * (K₁ + 1)⁻¹`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Unit-modulus 1D reflection phase `e^{-2πi a / (2M)}` when `b = true`. -/
def reflPhase1D (M : ℕ) (b : Bool) (a : ℤ) : ℂ :=
  if b then Complex.exp (((-(2 * Real.pi * (a : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) else 1

/-- Unit-modulus 2D reflection phase under `reflect2D M g`. -/
def reflPhase2D (M : ℕ) (g : Bool × Bool) (k : ℤ × ℤ) : ℂ :=
  reflPhase1D M g.1 k.1 * reflPhase1D M g.2 k.2

theorem norm_reflPhase2D (M : ℕ) (g : Bool × Bool) (k : ℤ × ℤ) : ‖reflPhase2D M g k‖ = 1 := by
  have h1 : ∀ (b : Bool) (a : ℤ), ‖reflPhase1D M b a‖ = 1 := fun b a => by
    cases b
    · simp [reflPhase1D]
    · simp only [reflPhase1D, ↓reduceIte]; exact Complex.norm_exp_ofReal_mul_I _
  unfold reflPhase2D; rw [norm_mul, h1, h1, one_mul]

/-- Exact `G₄` phase covariance of `latExp (2 * M)`. -/
theorem latExp_reflect2D {M : ℕ} (hM : 1 ≤ M) (g : Bool × Bool) (k : ℤ × ℤ)
    (z : Fin (2 * M) × Fin (2 * M)) :
    latExp (2 * M) k (reflect2D M g z) = reflPhase2D M g k * latExp (2 * M) (flipFreq2D (2 * M) g k) z := by
  have hN : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
  have h1d : ∀ (b : Bool) (a : ℤ) (i : Fin (2 * M)),
      Complex.exp (((2 * Real.pi * ((a : ℝ) * ((reflect1D M b i).1 : ℝ)) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        reflPhase1D M b a *
          Complex.exp (((2 * Real.pi * ((flipFreq1D (2 * M) b a : ℝ) * (i.1 : ℝ)) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := fun b a i => by
    cases b
    · simp [reflect1D, reflPhase1D, flipFreq1D]
    · simp only [reflect1D, reflPhase1D, flipFreq1D, ↓reduceIte, negMod1D]
      rw [← Complex.exp_add]
      have hcast_i : ((2 * M - 1 - i.1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) - 1 - (i.1 : ℝ) := by
        have : 2 * M - 1 - i.1 + 1 + i.1 = 2 * M := by omega
        have hR : ((2 * M - 1 - i.1 : ℕ) : ℝ) + 1 + (i.1 : ℝ) = ((2 * M : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hphase : ∃ q : ℤ, 2 * Real.pi * ((a : ℝ) * ((2 * M - 1 - i.1 : ℕ) : ℝ)) / ((2 * M : ℕ) : ℝ) =
          (-(2 * Real.pi * (a : ℝ) / ((2 * M : ℕ) : ℝ)) +
            2 * Real.pi * (((if a = -(((2 * M) / 2 : ℕ) : ℤ) ∧ (2 * M) % 2 = 0 then a else -a : ℤ) : ℝ) * (i.1 : ℝ)) / ((2 * M : ℕ) : ℝ)) +
            (q : ℝ) * (2 * Real.pi) := by
        split_ifs with hnyq
        · rcases hnyq with ⟨ha, _⟩
          refine ⟨-(M : ℤ) + (i.1 : ℤ), ?_⟩
          have hdiv : (2 * M) / 2 = M := by omega
          rw [hdiv] at ha
          have haR : (a : ℝ) = -(M : ℝ) := by exact_mod_cast ha
          rw [hcast_i, haR]; push_cast; field_simp [hN.ne']; ring
        · refine ⟨a, ?_⟩
          rw [hcast_i]; push_cast; field_simp [hN.ne']; ring
      obtain ⟨q, hq⟩ := hphase
      rw [hq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_add, add_mul]
      have h2pi : (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit : ∀ (q : ℤ × ℤ) (w : Fin (2 * M) × Fin (2 * M)),
      latExp (2 * M) q w =
        Complex.exp (((2 * Real.pi * ((q.1 : ℝ) * (w.1.1 : ℝ)) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * ((q.2 : ℝ) * (w.2.1 : ℝ)) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := fun q w => by
    unfold latExp latPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, hsplit, reflect2D, flipFreq2D, reflPhase2D, h1d g.1 k.1 z.1, h1d g.2 k.2 z.2]; ring

/-- Smeared single-square discrete Neumann Wick power `δ² ∑_{x ∈ Fin M × Fin M} W_n(v_{K}(x), φ_{Neu, K}(x)) f(x)`. -/
def sqNeuWickSmeared (m : ℝ) (M K n : ℕ) (f : Fin M × Fin M → ℝ) (ω : GFFSample) : ℝ :=
  ((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M,
    wickPoly n (sqNeuVarCutoff m M K x) (sqNeuFieldCutoff m M K ω x) * f x

private def sqNeuMode (M : ℕ) (k : ℤ × ℤ) (x : Fin M × Fin M) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ g : Bool × Bool, latExp (2 * M) k (reflect2D M g (embedSq x))

private lemma sqNeuCovCutoff_spec {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (K : ℕ) (x y : Fin M × Fin M) :
    (sqNeuCovCutoff m M K x y : ℂ) =
      ∑ k ∈ latCutoffModes (2 * M) K,
        ((latTorusEig 2 m (2 * M) k)⁻¹ : ℂ) * (sqNeuMode M k x * starRingEnd ℂ (sqNeuMode M k y)) := by
  have h2M : 1 ≤ 2 * M := by omega
  rw [sqNeuCovCutoff_eq_quarter_sum hM m K x y]; push_cast
  simp_rw [latCov_ofReal_eq_sum_latExp zero_lt_two m h2M K]
  have hswap1 : ∀ g₁ : Bool × Bool,
      ∑ g₂ : Bool × Bool, ∑ k ∈ latCutoffModes (2 * M) K,
        ((latTorusEig 2 m (2 * M) k)⁻¹ : ℂ) * (latExp (2 * M) k (reflect2D M g₁ (embedSq x)) *
          starRingEnd ℂ (latExp (2 * M) k (reflect2D M g₂ (embedSq y)))) =
      ∑ k ∈ latCutoffModes (2 * M) K, ∑ g₂ : Bool × Bool,
        ((latTorusEig 2 m (2 * M) k)⁻¹ : ℂ) * (latExp (2 * M) k (reflect2D M g₁ (embedSq x)) *
          starRingEnd ℂ (latExp (2 * M) k (reflect2D M g₂ (embedSq y)))) := fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [sqNeuMode]; simp only [map_mul, map_inv₀, map_ofNat, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => by ring

private lemma sqNeuCovCutoff_pow_sum_eq {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (K n : ℕ)
    (f : Fin M × Fin M → ℝ) :
    let J : (Fin n → ℤ × ℤ) → ℂ := fun p =>
      (((M : ℝ)⁻¹) ^ 2 : ℂ) * ∑ x : Fin M × Fin M, (f x : ℂ) * ∏ i : Fin n, sqNeuMode M (p i) x
    (((M : ℝ)⁻¹) ^ 4) * ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
        (sqNeuCovCutoff m M K x y) ^ n * (f x * f y) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K),
        (∏ i : Fin n, (latTorusEig 2 m (2 * M) (p i))⁻¹) * ‖J p‖ ^ 2 := by
  intro J
  apply Complex.ofReal_injective; push_cast
  have hpow : ∀ x y : Fin M × Fin M, ((sqNeuCovCutoff m M K x y : ℂ)) ^ n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K),
        (∏ i : Fin n, ((latTorusEig 2 m (2 * M) (p i))⁻¹ : ℂ)) *
          ((∏ i : Fin n, sqNeuMode M (p i) x) * starRingEnd ℂ (∏ i : Fin n, sqNeuMode M (p i) y)) := fun x y => by
    rw [sqNeuCovCutoff_spec hM m K x y, Finset.sum_pow']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod]
  simp_rw [hpow, Finset.sum_mul]
  have hswap : ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
        ∑ p ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K),
          (∏ i : Fin n, ((latTorusEig 2 m (2 * M) (p i))⁻¹ : ℂ)) *
            ((∏ i : Fin n, sqNeuMode M (p i) x) * starRingEnd ℂ (∏ i : Fin n, sqNeuMode M (p i) y)) * ((f x : ℂ) * (f y : ℂ)) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K),
        ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
          (∏ i : Fin n, ((latTorusEig 2 m (2 * M) (p i))⁻¹ : ℂ)) *
            ((∏ i : Fin n, sqNeuMode M (p i) x) * starRingEnd ℂ (∏ i : Fin n, sqNeuMode M (p i) y)) * ((f x : ℂ) * (f y : ℂ)) :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hnorm : (‖J p‖ : ℂ) ^ 2 = J p * starRingEnd ℂ (J p) := by rw [mul_comm, Complex.conj_mul']
  rw [hnorm]; dsimp only [J]
  simp only [map_mul, map_pow, Complex.conj_ofReal, map_sum]
  have hRHS : (∏ i : Fin n, ((latTorusEig 2 m (2 * M) (p i))⁻¹ : ℂ)) *
      ((((M : ℝ)⁻¹ ^ 2 : ℂ) * ∑ x : Fin M × Fin M, (f x : ℂ) * ∏ i : Fin n, sqNeuMode M (p i) x) *
       (((M : ℝ)⁻¹ ^ 2 : ℂ) * ∑ y : Fin M × Fin M, (f y : ℂ) * starRingEnd ℂ (∏ i : Fin n, sqNeuMode M (p i) y))) =
      ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
        (((M : ℝ)⁻¹) ^ 4 : ℂ) * ((∏ i : Fin n, ((latTorusEig 2 m (2 * M) (p i))⁻¹ : ℂ)) *
          ((∏ i : Fin n, sqNeuMode M (p i) x) * starRingEnd ℂ (∏ i : Fin n, sqNeuMode M (p i) y)) * ((f x : ℂ) * (f y : ℂ))) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by push_cast; ring
  rw [hRHS, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by push_cast; ring

/-- Zero-extension of `f : Fin M × Fin M → ℝ` to the upper-left quadrant of `Fin (2 * M) × Fin (2 * M)`. -/
def sqZeroExt (M : ℕ) (f : Fin M × Fin M → ℝ) (z : Fin (2 * M) × Fin (2 * M)) : ℝ :=
  if h : z.1.1 < M ∧ z.2.1 < M then f (⟨z.1.1, h.1⟩, ⟨z.2.1, h.2⟩) else 0

private lemma sqNeuMode_coeff_eq {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (f : Fin M × Fin M → ℝ)
    (p : Fin n → ℤ × ℤ) :
    (((M : ℝ)⁻¹) ^ 2 : ℂ) * ∑ x : Fin M × Fin M, (f x : ℂ) * ∏ i : Fin n, sqNeuMode M (p i) x =
      (4 / (2 : ℂ) ^ n) * ∑ σ : Fin n → Bool × Bool,
        (∏ i : Fin n, reflPhase2D M (σ i) (p i)) * latFHat (2 * M) (sqZeroExt M f) (∑ i, flipFreq2D (2 * M) (σ i) (p i)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hprod_exp : ∀ (q : Fin n → ℤ × ℤ) (z : Fin (2 * M) × Fin (2 * M)),
      ∏ i : Fin n, latExp (2 * M) (q i) z = latExp (2 * M) (∑ i, q i) z := fun q z => by
    have : ∀ s : Finset (Fin n), ∏ i ∈ s, latExp (2 * M) (q i) z = latExp (2 * M) (∑ i ∈ s, q i) z := fun s => by
      induction s using Finset.induction_on with
      | empty => exact (latExp_zero (2 * M) z).symm
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, latExp_add, ih]
    exact this Finset.univ
  have hlatF : ∀ q : ℤ × ℤ, ((2 * (M : ℂ)) ^ 2) * latFHat (2 * M) (sqZeroExt M f) q =
      ∑ x : Fin M × Fin M, (f x : ℂ) * latExp (2 * M) q (embedSq x) := fun q => by
    unfold latFHat
    have h2Mne : ((2 * (M : ℂ)) ^ 2) ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero (by exact_mod_cast hMpos.ne'))
    rw [show (((((2 * M : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((2 * (M : ℂ)) ^ 2)⁻¹ by push_cast; ring,
      ← mul_assoc, mul_inv_cancel₀ h2Mne, one_mul]
    let S : Finset (Fin (2 * M) × Fin (2 * M)) := Finset.univ.image embedSq
    rw [← Finset.sum_subset (Finset.subset_univ S) fun z _ hz => by
        have hnot : ¬ (z.1.1 < M ∧ z.2.1 < M) := fun ⟨h1, h2⟩ =>
          hz (Finset.mem_image.mpr ⟨(⟨z.1.1, h1⟩, ⟨z.2.1, h2⟩), Finset.mem_univ _, by ext <;> rfl⟩)
        simp [sqZeroExt, hnot],
      Finset.sum_image fun x _ y _ h => Prod.ext (Fin.ext (by simpa [embedSq] using congrArg (fun p => p.1.1) h))
        (Fin.ext (by simpa [embedSq] using congrArg (fun p => p.2.1) h))]
    exact Finset.sum_congr rfl fun x _ => by simp [sqZeroExt, embedSq, x.1.isLt, x.2.isLt]
  have hprod_sum : ∀ x : Fin M × Fin M,
      ∏ i : Fin n, sqNeuMode M (p i) x =
      ((2 : ℂ) ^ n)⁻¹ * ∑ σ : Fin n → Bool × Bool,
        (∏ i : Fin n, reflPhase2D M (σ i) (p i)) * latExp (2 * M) (∑ i, flipFreq2D (2 * M) (σ i) (p i)) (embedSq x) := fun x => by
    dsimp only [sqNeuMode]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [latExp_reflect2D hM]; rw [Finset.prod_mul_distrib, hprod_exp]
  simp_rw [hprod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hpull : ∑ x : Fin M × Fin M, (((M : ℝ)⁻¹) ^ 2 : ℂ) *
        ((f x : ℂ) * (((2 : ℂ) ^ n)⁻¹ * ((∏ i, reflPhase2D M (σ i) (p i)) *
          latExp (2 * M) (∑ i, flipFreq2D (2 * M) (σ i) (p i)) (embedSq x)))) =
      (((M : ℝ)⁻¹) ^ 2 : ℂ) * ((2 : ℂ) ^ n)⁻¹ * (∏ i, reflPhase2D M (σ i) (p i)) *
        ∑ x : Fin M × Fin M, (f x : ℂ) * latExp (2 * M) (∑ i, flipFreq2D (2 * M) (σ i) (p i)) (embedSq x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlatF' := hlatF (∑ i, flipFreq2D (2 * M) (σ i) (p i))
  rw [hpull, ← hlatF']
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  push_cast; field_simp [hMc]; ring

private lemma sqNeuMode_coeff_norm_sq_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (f : Fin M × Fin M → ℝ)
    (p : Fin n → ℤ × ℤ) :
    ‖(((M : ℝ)⁻¹) ^ 2 : ℂ) * ∑ x : Fin M × Fin M, (f x : ℂ) * ∏ i : Fin n, sqNeuMode M (p i) x‖ ^ 2 ≤
      16 * ∑ σ : Fin n → Bool × Bool, ‖latFHat (2 * M) (sqZeroExt M f) (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ^ 2 := by
  rw [sqNeuMode_coeff_eq hM n f p, norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_ofNat, mul_pow, div_pow]
  let g : (Fin n → Bool × Bool) → ℝ := fun σ => ‖latFHat (2 * M) (sqZeroExt M f) (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖
  have htri : ‖∑ σ : Fin n → Bool × Bool, (∏ i, reflPhase2D M (σ i) (p i)) *
        latFHat (2 * M) (sqZeroExt M f) (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ≤
      ∑ σ : Fin n → Bool × Bool, g σ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => by
      dsimp only [g]; rw [norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_reflPhase2D M (σ i) (p i), one_mul])
  have hcs : (∑ σ : Fin n → Bool × Bool, g σ) ^ 2 ≤ ((4 : ℝ) ^ n) * ∑ σ : Fin n → Bool × Bool, (g σ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool × Bool)) (fun _ => (1 : ℝ)) g
    have hcard : ((Finset.univ : Finset (Fin n → Bool × Bool)).card : ℝ) = (4 : ℝ) ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow]; norm_num
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
    exact h1
  have hsq : ‖∑ σ : Fin n → Bool × Bool, (∏ i, reflPhase2D M (σ i) (p i)) *
        latFHat (2 * M) (sqZeroExt M f) (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ^ 2 ≤
      ((4 : ℝ) ^ n) * ∑ σ : Fin n → Bool × Bool, (g σ) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have h4eq : ((4 : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2) * (4 : ℝ) ^ n = 16 := by
    have h24 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h24, div_mul_cancel₀ _ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]; norm_num
  have hcoef_nn : (0 : ℝ) ≤ (4 : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsq hcoef_nn).trans_eq (by rw [← mul_assoc, h4eq])

/-- **Uniform-in-`(M, m ≥ 1)` `L²` tail bound for smeared single-square Neumann Wick powers:**
reduces directly to `integral_latWickSmeared_sub_sq_le` on `T²_{2, 2M}` via `latExp_reflect2D`. -/
theorem integral_sqNeuWickSmeared_sub_sq_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {n : ℕ} (hn : 1 ≤ n) (f : Fin M × Fin M → ℝ) :
    ∫ ω, (sqNeuWickSmeared m M K₂ n f ω - sqNeuWickSmeared m M K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
      (4 : ℝ) ^ (n + 1) * latWickConvConst 2 1 n * (((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M, (f x) ^ 2) *
        ((K₁ : ℝ) + 1)⁻¹ := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have h2M : 1 ≤ 2 * M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f₀ : Fin (2 * M) × Fin (2 * M) → ℝ := sqZeroExt M f
  have hf₀_sq : ∑ z : Fin (2 * M) × Fin (2 * M), (f₀ z) ^ 2 = ∑ x : Fin M × Fin M, (f x) ^ 2 := by
    let S : Finset (Fin (2 * M) × Fin (2 * M)) := Finset.univ.image embedSq
    rw [← Finset.sum_subset (Finset.subset_univ S) fun z _ hz => by
        have hnot : ¬ (z.1.1 < M ∧ z.2.1 < M) := fun ⟨h1, h2⟩ =>
          hz (Finset.mem_image.mpr ⟨(⟨z.1.1, h1⟩, ⟨z.2.1, h2⟩), Finset.mem_univ _, by ext <;> rfl⟩)
        simp [f₀, sqZeroExt, hnot],
      Finset.sum_image fun x _ y _ h => Prod.ext (Fin.ext (by simpa [embedSq] using congrArg (fun p => p.1.1) h))
        (Fin.ext (by simpa [embedSq] using congrArg (fun p => p.2.1) h))]
    exact Finset.sum_congr rfl fun x _ => by simp [f₀, sqZeroExt, embedSq, x.1.isLt, x.2.isLt]
  let J : (Fin n → ℤ × ℤ) → ℂ := fun p =>
    (((M : ℝ)⁻¹) ^ 2 : ℂ) * ∑ x : Fin M × Fin M, (f x : ℂ) * ∏ i : Fin n, sqNeuMode M (p i) x
  have hmem_lin : ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) (v : ℝ),
      MemLp (fun ω => wickPoly n v (∑ k ∈ S, a k * ω k)) 2 (gffMeasure 1 zero_lt_one) := fun S a v => by
    obtain ⟨C, hC, hb⟩ := wickPoly_bound n v
    have hcm : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (fun ω => 1 + ∑ k ∈ S, |a k| * |ω k|) r (gffMeasure 1 zero_lt_one) := fun r hr =>
      (memLp_const (1 : ℝ)).add ((memLp_finsetSum' (f := fun k (ω : GFFSample) => |a k| * |ω k|) S fun k _ =>
        ((memLp_gff_eval 1 zero_lt_one k r hr).norm).const_mul _).ae_eq (Eventually.of_forall fun ω => by simp [Finset.sum_apply]))
    exact ((memLp_pow_of_memLp_all hcm n 2 (by simp)).const_mul C).mono'
      ((continuous_wickPoly n v).measurable.comp (Finset.measurable_sum S fun k _ =>
        measurable_const.mul (measurable_pi_apply k))).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
        have htri : |∑ k ∈ S, a k * ω k| ≤ ∑ k ∈ S, |a k| * |ω k| :=
          (Finset.abs_sum_le_sum_abs (fun k => a k * ω k) S).trans (Finset.sum_le_sum fun k _ => (abs_mul (a k) (ω k)).le)
        linarith) n) hC))
  have hmem_pt : ∀ K x, MemLp (fun ω => wickPoly n (sqNeuVarCutoff m M K x) (sqNeuFieldCutoff m M K ω x)) 2 (gffMeasure 1 zero_lt_one) := fun K x => by
    have hrew : ∀ ω, sqNeuFieldCutoff m M K ω x =
        ∑ k ∈ latCutoffModes (2 * M) K, ((1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k *
          ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x))) * ω k := fun ω => by
      unfold sqNeuFieldCutoff latFieldCutoff; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hrew]; exact hmem_lin _ _ _
  have hinner : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      ∫ ω, sqNeuWickSmeared m M M₁ n f ω * sqNeuWickSmeared m M M₂ n f ω ∂gffMeasure 1 zero_lt_one =
        (n.factorial : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) M₁),
          (∏ i : Fin n, (latTorusEig 2 m (2 * M) (p i))⁻¹) * ‖J p‖ ^ 2 := fun M₁ M₂ hMle => by
    have hrew : (fun ω => sqNeuWickSmeared m M M₁ n f ω * sqNeuWickSmeared m M M₂ n f ω) =
        fun ω => (((M : ℝ)⁻¹) ^ 4) * ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
          (f x * f y) * (wickPoly n (sqNeuVarCutoff m M M₁ x) (sqNeuFieldCutoff m M M₁ ω x) *
            wickPoly n (sqNeuVarCutoff m M M₂ y) (sqNeuFieldCutoff m M M₂ ω y)) := funext fun ω => by
      unfold sqNeuWickSmeared
      rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun _ _ _ => by ring,
        ← pow_mul, show 2 * 2 = 4 by rfl, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hint : ∀ x y, Integrable (fun ω => wickPoly n (sqNeuVarCutoff m M M₁ x) (sqNeuFieldCutoff m M M₁ ω x) *
        wickPoly n (sqNeuVarCutoff m M M₂ y) (sqNeuFieldCutoff m M M₂ ω y)) (gffMeasure 1 zero_lt_one) := fun x y =>
      (hmem_pt M₁ x).integrable_mul (hmem_pt M₂ y)
    rw [hrew, integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hint x y).const_mul _]
    have hstep : ∀ x, ∫ ω, ∑ y, (f x * f y) * (wickPoly n (sqNeuVarCutoff m M M₁ x) (sqNeuFieldCutoff m M M₁ ω x) *
          wickPoly n (sqNeuVarCutoff m M M₂ y) (sqNeuFieldCutoff m M M₂ ω y)) ∂gffMeasure 1 zero_lt_one =
        (n.factorial : ℝ) * ∑ y, (sqNeuCovCutoff m M M₁ x y) ^ n * (f x * f y) := fun x => by
      rw [integral_finsetSum _ fun y _ => (hint x y).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, integral_wickPoly_sqNeuFieldCutoff_mul hM hm hMle n n x y]; simp; ring
    simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc, mul_comm (((M : ℝ)⁻¹) ^ 4), mul_assoc]
    rw [sqNeuCovCutoff_pow_sum_eq hM m M₁ n f]
  have hsm_int : ∀ M₁ M₂, Integrable (fun ω => sqNeuWickSmeared m M M₁ n f ω * sqNeuWickSmeared m M M₂ n f ω)
      (gffMeasure 1 zero_lt_one) := fun M₁ M₂ => by
    have hm1 : MemLp (sqNeuWickSmeared m M M₁ n f) 2 (gffMeasure 1 zero_lt_one) :=
      ((memLp_finsetSum' Finset.univ fun x _ => ((hmem_pt M₁ x).const_mul (f x)).ae_eq
        (Eventually.of_forall fun _ => mul_comm _ _)).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply])).const_mul _
    have hm2 : MemLp (sqNeuWickSmeared m M M₂ n f) 2 (gffMeasure 1 zero_lt_one) :=
      ((memLp_finsetSum' Finset.univ fun x _ => ((hmem_pt M₂ x).const_mul (f x)).ae_eq
        (Eventually.of_forall fun _ => mul_comm _ _)).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply])).const_mul _
    exact hm1.integrable_mul hm2
  let P₁ := Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K₁)
  let P₂ := Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) K₂)
  have hPsub : P₁ ⊆ P₂ := fun p hp => Fintype.mem_piFinset.mpr fun i => latCutoffModes_mono (2 * M) hK (Fintype.mem_piFinset.mp hp i)
  have hsub_neu : ∫ ω, (sqNeuWickSmeared m M K₂ n f ω - sqNeuWickSmeared m M K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one =
      (n.factorial : ℝ) * ∑ p ∈ P₂ \ P₁, (∏ i : Fin n, (latTorusEig 2 m (2 * M) (p i))⁻¹) * ‖J p‖ ^ 2 := by
    have h1 := integral_add ((hsm_int K₂ K₂).sub ((hsm_int K₁ K₂).const_mul 2)) (hsm_int K₁ K₁)
    have h2 := integral_sub (hsm_int K₂ K₂) ((hsm_int K₁ K₂).const_mul 2)
    simp only [Pi.sub_apply] at h1
    rw [show (fun ω => (sqNeuWickSmeared m M K₂ n f ω - sqNeuWickSmeared m M K₁ n f ω) ^ 2) =
        fun ω => (sqNeuWickSmeared m M K₂ n f ω * sqNeuWickSmeared m M K₂ n f ω -
          2 * (sqNeuWickSmeared m M K₁ n f ω * sqNeuWickSmeared m M K₂ n f ω)) +
          sqNeuWickSmeared m M K₁ n f ω * sqNeuWickSmeared m M K₁ n f ω from funext fun _ => by ring,
      h1, h2, integral_const_mul, hinner K₂ K₂ le_rfl, hinner K₁ K₂ hK, hinner K₁ K₁ le_rfl, ← Finset.sum_sdiff hPsub]; ring
  have hσ_eq : ∀ σ : Fin n → Bool × Bool,
      ∑ p ∈ P₂ \ P₁, (∏ i : Fin n, (latTorusEig 2 m (2 * M) (p i))⁻¹) *
          ‖latFHat (2 * M) f₀ (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ^ 2 =
      ∑ q ∈ P₂ \ P₁, (∏ i : Fin n, (latTorusEig 2 m (2 * M) (q i))⁻¹) * ‖latFHat (2 * M) f₀ (∑ i, q i)‖ ^ 2 := fun σ => by
    refine Finset.sum_nbij (fun p i => flipFreq2D (2 * M) (σ i) (p i))
      (fun p hp => by
        rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp ⊢
        exact ⟨fun i => flipFreq2D_mem_cutoff (σ i) (hp.1 i), fun h1 => hp.2 fun i => by
          simpa [flipFreq2D_invol (σ i) (Finset.mem_inter.mp (hp.1 i)).1] using flipFreq2D_mem_cutoff (σ i) (h1 i)⟩)
      (fun p₁ hp₁ p₂ hp₂ h => funext fun i => by
        have hi := congrArg (flipFreq2D (2 * M) (σ i)) (congrFun h i)
        have h1F := (Finset.mem_inter.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hp₁).1 i)).1
        have h2F := (Finset.mem_inter.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hp₂).1 i)).1
        rwa [flipFreq2D_invol (σ i) h1F, flipFreq2D_invol (σ i) h2F] at hi)
      (fun q hq => by
        rw [Finset.mem_coe, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hq
        refine ⟨fun i => flipFreq2D (2 * M) (σ i) (q i), Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Fintype.mem_piFinset.mpr fun i => flipFreq2D_mem_cutoff (σ i) (hq.1 i), fun h1 => hq.2 fun i => by
            simpa [flipFreq2D_invol (σ i) (Finset.mem_inter.mp (hq.1 i)).1] using
              flipFreq2D_mem_cutoff (σ i) (Fintype.mem_piFinset.mp h1 i)⟩),
          funext fun i => flipFreq2D_invol (σ i) (Finset.mem_inter.mp (hq.1 i)).1⟩)
      fun p _ => by congr 1; exact Finset.prod_congr rfl fun i _ => by rw [latTorusEig_flipFreq2D (by norm_num)]
  have hlat_sub : (2 : ℝ) ^ 4 * (n.factorial : ℝ) *
      ∑ q ∈ P₂ \ P₁, (∏ i : Fin n, (latTorusEig 2 m (2 * M) (q i))⁻¹) * ‖latFHat (2 * M) f₀ (∑ i, q i)‖ ^ 2 =
      ∫ ω, (latWickSmeared 2 m (2 * M) K₂ n f₀ ω - latWickSmeared 2 m (2 * M) K₁ n f₀ ω) ^ 2 ∂gffMeasure 1 zero_lt_one := by
    have hlat_mem : ∀ K, MemLp (latWickSmeared 2 m (2 * M) K n f₀) 2 (gffMeasure 1 zero_lt_one) := fun K =>
      memLp_of_isModePoly (isModePoly_latWickSmeared 2 m (2 * M) K n f₀) 2 (by simp)
    have hlat_in : ∀ M₁ M₂, M₁ ≤ M₂ →
        ∫ ω, latWickSmeared 2 m (2 * M) M₁ n f₀ ω * latWickSmeared 2 m (2 * M) M₂ n f₀ ω ∂gffMeasure 1 zero_lt_one =
          (2 : ℝ) ^ 4 * (n.factorial : ℝ) *
            ∑ q ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes (2 * M) M₁),
              (∏ i : Fin n, (latTorusEig 2 m (2 * M) (q i))⁻¹) * ‖latFHat (2 * M) f₀ (∑ i, q i)‖ ^ 2 := fun M₁ M₂ hle => by
      have hint_p : ∀ x y, Integrable (fun ω =>
          wickPoly n (latVar 2 m (2 * M) M₁) (latFieldCutoff 2 m (2 * M) M₁ ω x) *
          wickPoly n (latVar 2 m (2 * M) M₂) (latFieldCutoff 2 m (2 * M) M₂ ω y)) (gffMeasure 1 zero_lt_one) := fun x y =>
        (hmem_lin (latCutoffModes (2 * M) M₁) (fun k => latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k x) _).integrable_mul
          (hmem_lin (latCutoffModes (2 * M) M₂) (fun k => latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k y) _)
      have hrew : (fun ω => latWickSmeared 2 m (2 * M) M₁ n f₀ ω * latWickSmeared 2 m (2 * M) M₂ n f₀ ω) =
          fun ω => (latSpacing 2 (2 * M)) ^ 4 * ∑ x, ∑ y, (f₀ x * f₀ y) *
            (wickPoly n (latVar 2 m (2 * M) M₁) (latFieldCutoff 2 m (2 * M) M₁ ω x) *
             wickPoly n (latVar 2 m (2 * M) M₂) (latFieldCutoff 2 m (2 * M) M₂ ω y)) := funext fun ω => by
        unfold latWickSmeared
        rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun _ _ _ => by ring,
          ← pow_mul, show 2 * 2 = 4 by rfl, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hint_p x y).const_mul _]
      have hst : ∀ x, ∫ ω, ∑ y, (f₀ x * f₀ y) * (wickPoly n (latVar 2 m (2 * M) M₁) (latFieldCutoff 2 m (2 * M) M₁ ω x) *
            wickPoly n (latVar 2 m (2 * M) M₂) (latFieldCutoff 2 m (2 * M) M₂ ω y)) ∂gffMeasure 1 zero_lt_one =
          (n.factorial : ℝ) * ∑ y, (latCov 2 m (2 * M) M₁ x y) ^ n * (f₀ x * f₀ y) := fun x => by
        rw [integral_finsetSum _ fun y _ => (hint_p x y).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul, integral_wickPoly_latFieldCutoff_mul zero_lt_two hm h2M hle n n x y]; simp; ring
      simp_rw [hst, ← Finset.mul_sum]
      rw [← latCov_pow_sum_eq_convSum zero_lt_two m h2M M₁ n f₀]; unfold latSpacing; rw [div_pow, div_eq_mul_inv]; ring
    have hI22 : Integrable (fun ω => latWickSmeared 2 m (2 * M) K₂ n f₀ ω * latWickSmeared 2 m (2 * M) K₂ n f₀ ω) (gffMeasure 1 zero_lt_one) :=
      (hlat_mem K₂).integrable_mul (hlat_mem K₂)
    have hI12 : Integrable (fun ω => latWickSmeared 2 m (2 * M) K₁ n f₀ ω * latWickSmeared 2 m (2 * M) K₂ n f₀ ω) (gffMeasure 1 zero_lt_one) :=
      (hlat_mem K₁).integrable_mul (hlat_mem K₂)
    have hI11 : Integrable (fun ω => latWickSmeared 2 m (2 * M) K₁ n f₀ ω * latWickSmeared 2 m (2 * M) K₁ n f₀ ω) (gffMeasure 1 zero_lt_one) :=
      (hlat_mem K₁).integrable_mul (hlat_mem K₁)
    have h1 := integral_add (hI22.sub (hI12.const_mul 2)) hI11
    have h2 := integral_sub hI22 (hI12.const_mul 2)
    simp only [Pi.sub_apply] at h1
    rw [show (fun ω => (latWickSmeared 2 m (2 * M) K₂ n f₀ ω - latWickSmeared 2 m (2 * M) K₁ n f₀ ω) ^ 2) =
        fun ω => (latWickSmeared 2 m (2 * M) K₂ n f₀ ω * latWickSmeared 2 m (2 * M) K₂ n f₀ ω -
          2 * (latWickSmeared 2 m (2 * M) K₁ n f₀ ω * latWickSmeared 2 m (2 * M) K₂ n f₀ ω)) +
          latWickSmeared 2 m (2 * M) K₁ n f₀ ω * latWickSmeared 2 m (2 * M) K₁ n f₀ ω from funext fun _ => by ring,
      h1, h2, integral_const_mul, hlat_in K₂ K₂ le_rfl, hlat_in K₁ K₂ hK, hlat_in K₁ K₁ le_rfl, ← Finset.sum_sdiff hPsub]; ring
  have hcomp : ∫ ω, (sqNeuWickSmeared m M K₂ n f ω - sqNeuWickSmeared m M K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
      (4 : ℝ) ^ n * ∫ ω, (latWickSmeared 2 m (2 * M) K₂ n f₀ ω - latWickSmeared 2 m (2 * M) K₁ n f₀ ω) ^ 2 ∂gffMeasure 1 zero_lt_one := by
    rw [hsub_neu, ← hlat_sub]
    calc (n.factorial : ℝ) * ∑ p ∈ P₂ \ P₁, (∏ i, (latTorusEig 2 m (2 * M) (p i))⁻¹) * ‖J p‖ ^ 2
        ≤ (n.factorial : ℝ) * ∑ p ∈ P₂ \ P₁, (∏ i, (latTorusEig 2 m (2 * M) (p i))⁻¹) *
            (16 * ∑ σ : Fin n → Bool × Bool, ‖latFHat (2 * M) f₀ (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sqNeuMode_coeff_norm_sq_le hM n f p)
            (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (latTorusEig_pos zero_lt_two hm (2 * M) _).le)) (by positivity)
      _ = 16 * (n.factorial : ℝ) * ∑ σ : Fin n → Bool × Bool, ∑ p ∈ P₂ \ P₁,
            (∏ i, (latTorusEig 2 m (2 * M) (p i))⁻¹) * ‖latFHat (2 * M) f₀ (∑ i, flipFreq2D (2 * M) (σ i) (p i))‖ ^ 2 := by
          simp_rw [← mul_assoc, mul_comm _ (16 : ℝ), mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]; ring_nf
      _ = (4 : ℝ) ^ n * ((2 : ℝ) ^ 4 * (n.factorial : ℝ) *
            ∑ q ∈ P₂ \ P₁, (∏ i, (latTorusEig 2 m (2 * M) (q i))⁻¹) * ‖latFHat (2 * M) f₀ (∑ i, q i)‖ ^ 2) := by
          simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  have hlat_bd := integral_latWickSmeared_sub_sq_le zero_lt_two hm h2M hK hn f₀
  rw [hf₀_sq] at hlat_bd
  have h2Msq : (((2 * M : ℕ) : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) * ((M : ℝ)⁻¹) ^ 2 := by
    push_cast; field_simp [hMpos.ne']; ring
  rw [h2Msq] at hlat_bd
  calc ∫ ω, (sqNeuWickSmeared m M K₂ n f ω - sqNeuWickSmeared m M K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one
      ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ 4 * latWickConvConst 2 m n * ((1 / 4 : ℝ) * ((M : ℝ)⁻¹) ^ 2 * ∑ x, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹) :=
        hcomp.trans (mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hlat_bd) (by positivity))
    _ = (4 : ℝ) ^ (n + 1) * latWickConvConst 2 m n * (((M : ℝ)⁻¹) ^ 2 * ∑ x, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
        rw [pow_succ]; ring
    _ ≤ (4 : ℝ) ^ (n + 1) * latWickConvConst 2 1 n * (((M : ℝ)⁻¹) ^ 2 * ∑ x, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
        gcongr; exact latWickConvConst_le_of_one_le hm1 n

end

end SymmetryPhysics.QFT2D.Phi42D
