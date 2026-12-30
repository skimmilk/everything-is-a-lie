/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonBase

/-!
# Uniform-in-`δ` Lattice Torus GFF, Wick Orthogonality, and `L²` Tail Bounds

Constructs the massive 2D lattice torus GFF probability measure `latTorusGFFMeasure` on
`(Fin N × Fin N) → ℝ` with covariance `C_{δ, T²_L} = (-Δ_δ + m²)⁻¹`, proves the uniform-in-`δ`
logarithmic UV variance bound, exact cross-cutoff Wick orthogonality, and the uniform-in-`δ`
algebraic `O((K + 1)⁻¹)` `L²` tail bound for smeared lattice Wick powers of every order `n ≥ 1`:

1. **UV-cutoff variance & lattice torus GFF (`latVar_le_log`, `latTorusGFFMeasure`):**
   realizes the discrete torus GFF as a finite-mode linear map on `gffMeasure 1`, proving exact
   cross-cutoff Wick orthogonality (`integral_wickPoly_latFieldCutoff_mul`).
2. **Uniform-in-`δ` `L²` tail bound (`latCov_ofReal_eq_sum_latExp`, `latCov_pow_sum_eq_convSum`,
   `integral_latWickSmeared_sub_sq_le`):**
   `E[(latWickSmeared K₂ n f - latWickSmeared K₁ n f)²] ≤ L⁴ C_{L,m,n} (N⁻² ∑ f²) (K₁ + 1)⁻¹`
   uniformly in `N ≥ 1`, `K₁ ≤ K₂`, `n ≥ 1`, and `f : Fin N × Fin N → ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. UV-Cutoff Mode Sets, Variance, Covariance, and Lattice Torus GFF -/

/-- UV-truncated discrete Fourier modes `latFreq2D N ∩ box2D K`. -/
def latCutoffModes (N K : ℕ) : Finset (ℤ × ℤ) := latFreq2D N ∩ box2D K

theorem latCutoffModes_mono (N : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    latCutoffModes N K₁ ⊆ latCutoffModes N K₂ := fun _ hk =>
  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1, box2D_mono hK (Finset.mem_inter.mp hk).2⟩

theorem latCutoffModes_negMod {N K : ℕ} {k : ℤ × ℤ} (hk : k ∈ latCutoffModes N K) :
    negMod N k ∈ latCutoffModes N K :=
  Finset.mem_inter.mpr ⟨negMod_mem_latFreq2D (Finset.mem_inter.mp hk).1,
    negMod_mem_box2D (Finset.mem_inter.mp hk).2⟩

theorem latCutoffModes_eq_full (N : ℕ) : latCutoffModes N N = latFreq2D N :=
  Finset.inter_eq_left.mpr (latFreq2D_subset_box2D N)

/-- Spatially constant UV-cutoff variance `c_{δ, K} = ∑_{k ∈ latCutoffModes N K} (latTorusEig L m N k)⁻¹`. -/
def latVar (L m : ℝ) (N K : ℕ) : ℝ := ∑ k ∈ latCutoffModes N K, (latTorusEig L m N k)⁻¹

/-- Full lattice torus diagonal covariance `c_δ = C_{δ,T²_L}(0, 0) = latVar L m N N`. -/
def latFullVar (L m : ℝ) (N : ℕ) : ℝ := latVar L m N N

/-- Explicit `N`-independent logarithmic variance constant for `latVar L m N K`. -/
def latVarLogConst (L m : ℝ) : ℝ :=
  (Real.pi ^ 2 / 4) * ((((Real.pi / 2) * L * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2)

theorem latVarLogConst_pos {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) : 0 < latVarLogConst L m := by
  unfold latVarLogConst; positivity

theorem latVar_nonneg {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) (N K : ℕ) : 0 ≤ latVar L m N K :=
  Finset.sum_nonneg fun k _ => inv_nonneg.mpr (latTorusEig_pos hL hm N k).le

/-- **Uniform-in-`δ` logarithmic UV variance bound:**
for every `N ≥ 1` and `K : ℕ`, `latVar L m N K ≤ latVarLogConst L m * (1 + log (K + 1))`. -/
theorem latVar_le_log {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    latVar L m N K ≤ latVarLogConst L m * (1 + Real.log ((K : ℝ) + 1)) := by
  set m' : ℝ := (Real.pi / 2) * L * m
  have hm' : 0 < m' := by positivity
  have hsum : latVar L m N K ≤ (Real.pi ^ 2 / 4) * gffVar m' K := by
    unfold latVar gffVar; rw [Finset.mul_sum]
    calc ∑ k ∈ latCutoffModes N K, (latTorusEig L m N k)⁻¹
        ≤ ∑ k ∈ latCutoffModes N K, (Real.pi ^ 2 / 4) * (gffEig m' k)⁻¹ :=
          Finset.sum_le_sum fun k hk => by
            have hge := latTorusEig_ge_continuum hL m hN (Finset.mem_inter.mp hk).1
            exact (inv_anti₀ (mul_pos (by positivity : 0 < 4 / Real.pi ^ 2) (gffEig_pos hm' k)) hge).trans_eq
              (by rw [mul_inv, inv_div])
      _ ≤ ∑ k ∈ box2D K, (Real.pi ^ 2 / 4) * (gffEig m' k)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun k _ _ => mul_nonneg (by positivity) (inv_nonneg.mpr (gffEig_pos hm' k).le)
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hgff := gffVar_le_log m' hm' K
  have h1 : gffVar m' K ≤ ((m' ^ 2)⁻¹ + 2 / Real.pi ^ 2) * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [inv_nonneg.mpr (sq_nonneg m')]
  exact hsum.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by unfold latVarLogConst; ring))

/-- Translation-invariant UV-cutoff covariance on `T²_{L,δ}`. -/
def latCov (L m : ℝ) (N K : ℕ) (x y : Fin N × Fin N) : ℝ :=
  ∑ k ∈ latCutoffModes N K, (latTorusEig L m N k)⁻¹ * Real.cos (latPhase N k x - latPhase N k y)

theorem latCov_self (L m : ℝ) (N K : ℕ) (x : Fin N × Fin N) :
    latCov L m N K x x = latVar L m N K := by simp [latCov, latVar]

/-- Mode rescaling weight realizing the lattice torus GFF on `GFFSample` under `gffMeasure 1`. -/
def latModeCoeff (L m : ℝ) (N : ℕ) (k : ℤ × ℤ) : ℝ :=
  Real.sqrt (gffEig 1 k) / Real.sqrt (latTorusEig L m N k)

/-- UV-cutoff discrete lattice field `φ_{δ, K}(ω, x)` realized on `GFFSample`. -/
def latFieldCutoff (L m : ℝ) (N K : ℕ) (ω : GFFSample) (x : Fin N × Fin N) : ℝ :=
  ∑ k ∈ latCutoffModes N K, latModeCoeff L m N k * latBasis N k x * ω k

/-- Full discrete lattice torus field `φ_δ(ω, x) = latFieldCutoff L m N N ω x`. -/
def latTorusField (L m : ℝ) (N : ℕ) (ω : GFFSample) (x : Fin N × Fin N) : ℝ :=
  latFieldCutoff L m N N ω x

theorem measurable_latTorusField (L m : ℝ) (N : ℕ) : Measurable (latTorusField L m N) :=
  measurable_pi_lambda _ fun _ => Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (measurable_pi_apply k)

/-- **Lattice torus GFF probability measure `μ_{δ,L}`** on `(Fin N × Fin N) → ℝ` with covariance
`C_{δ,T²_L} = (-Δ_δ + m²)⁻¹`. -/
def latTorusGFFMeasure (L : ℝ) (_hL : 0 < L) (m : ℝ) (_hm : 0 < m) (N : ℕ) :
    Measure (Fin N × Fin N → ℝ) :=
  (gffMeasure 1 zero_lt_one).map (latTorusField L m N)

instance instIsProbabilityMeasure_latTorusGFFMeasure (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) :
    IsProbabilityMeasure (latTorusGFFMeasure L hL m hm N) :=
  Measure.isProbabilityMeasure_map (measurable_latTorusField L m N).aemeasurable

/-- Exact cross-cutoff Wick orthogonality for `latFieldCutoff` under `gffMeasure 1`. -/
theorem integral_wickPoly_latFieldCutoff_mul {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (n r : ℕ) (x y : Fin N × Fin N) :
    ∫ ω, wickPoly n (latVar L m N K₁) (latFieldCutoff L m N K₁ ω x) *
        wickPoly r (latVar L m N K₂) (latFieldCutoff L m N K₂ ω y) ∂gffMeasure 1 zero_lt_one =
      if n = r then (n.factorial : ℝ) * (latCov L m N K₁ x y) ^ n else 0 := by
  let a : ℤ × ℤ → ℝ := fun k => if k ∈ latCutoffModes N K₁ then latModeCoeff L m N k * latBasis N k x else 0
  let b : ℤ × ℤ → ℝ := fun k => latModeCoeff L m N k * latBasis N k y
  have hsq : ∀ k, (latModeCoeff L m N k) ^ 2 * (gffEig 1 k)⁻¹ = (latTorusEig L m N k)⁻¹ := fun k => by
    unfold latModeCoeff
    rw [div_pow, Real.sq_sqrt (gffEig_pos zero_lt_one k).le, Real.sq_sqrt (latTorusEig_pos hL hm N k).le]
    field_simp [(gffEig_pos zero_lt_one k).ne', (latTorusEig_pos hL hm N k).ne']
  have hinv_neg : ∀ k, (latTorusEig L m N (negMod N k))⁻¹ = (latTorusEig L m N k)⁻¹ := fun k => by
    rw [latTorusEig_negMod hL.ne' m N k]
  have hX : ∀ ω, linMode (latCutoffModes N K₂) a ω = latFieldCutoff L m N K₁ ω x := fun ω => by
    unfold linMode latFieldCutoff
    rw [Finset.sum_congr rfl fun k _ => (by by_cases hk : k ∈ latCutoffModes N K₁ <;> simp [a, hk] :
        a k * ω k = if k ∈ latCutoffModes N K₁ then latModeCoeff L m N k * latBasis N k x * ω k else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (latCutoffModes_mono N hK)]
  have hY : ∀ ω, linMode (latCutoffModes N K₂) b ω = latFieldCutoff L m N K₂ ω y := fun _ => rfl
  have hvX : ∑ k ∈ latCutoffModes N K₂, (a k) ^ 2 * (gffEig 1 k)⁻¹ = latVar L m N K₁ := by
    rw [Finset.sum_congr rfl fun k _ => (by
      by_cases hk : k ∈ latCutoffModes N K₁
      · simp only [a, hk, ↓reduceIte]; rw [mul_pow, mul_right_comm, hsq k, sq]
      · simp [a, hk] :
      (a k) ^ 2 * (gffEig 1 k)⁻¹ = if k ∈ latCutoffModes N K₁ then (latTorusEig L m N k)⁻¹ * (latBasis N k x * latBasis N k x) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (latCutoffModes_mono N hK),
      sum_latBasis_mul_eq_cos hN (S := latCutoffModes N K₁) Finset.inter_subset_left
        (fun _ hk => latCutoffModes_negMod hk) (fun k => (latTorusEig L m N k)⁻¹) hinv_neg x x]
    simp [latVar]
  have hvY : ∑ k ∈ latCutoffModes N K₂, (b k) ^ 2 * (gffEig 1 k)⁻¹ = latVar L m N K₂ := by
    rw [Finset.sum_congr rfl fun k _ => (by simp only [b]; rw [mul_pow, mul_right_comm, hsq k, sq] :
        (b k) ^ 2 * (gffEig 1 k)⁻¹ = (latTorusEig L m N k)⁻¹ * (latBasis N k y * latBasis N k y)),
      sum_latBasis_mul_eq_cos hN (S := latCutoffModes N K₂) Finset.inter_subset_left
        (fun _ hk => latCutoffModes_negMod hk) (fun k => (latTorusEig L m N k)⁻¹) hinv_neg y y]
    simp [latVar]
  have hc : ∑ k ∈ latCutoffModes N K₂, a k * b k * (gffEig 1 k)⁻¹ = latCov L m N K₁ x y := by
    rw [Finset.sum_congr rfl fun k _ => (by
      by_cases hk : k ∈ latCutoffModes N K₁
      · simp only [a, b, hk, ↓reduceIte]
        rw [show latModeCoeff L m N k * latBasis N k x * (latModeCoeff L m N k * latBasis N k y) * (gffEig 1 k)⁻¹ =
            ((latModeCoeff L m N k) ^ 2 * (gffEig 1 k)⁻¹) * (latBasis N k x * latBasis N k y) by ring, hsq k]
      · simp [a, hk] :
      a k * b k * (gffEig 1 k)⁻¹ = if k ∈ latCutoffModes N K₁ then (latTorusEig L m N k)⁻¹ * (latBasis N k x * latBasis N k y) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (latCutoffModes_mono N hK),
      sum_latBasis_mul_eq_cos hN (S := latCutoffModes N K₁) Finset.inter_subset_left
        (fun _ hk => latCutoffModes_negMod hk) (fun k => (latTorusEig L m N k)⁻¹) hinv_neg x y]
    rfl
  have hmain := integral_wickPoly_linMode_mul 1 zero_lt_one (latCutoffModes N K₂) a b n r
  simp_rw [hX, hY, hvX, hvY, hc] at hmain; exact hmain

/-! ### 2. Smeared Lattice Wick Powers and Uniform-in-`δ` `L²` Tail Bound -/

/-- Spatially smeared lattice Wick power `δ² ∑_x :φ_{δ, K}(x)^n: f(x)`. -/
def latWickSmeared (L m : ℝ) (N K n : ℕ) (f : Fin N × Fin N → ℝ) (ω : GFFSample) : ℝ :=
  (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N,
    wickPoly n (latVar L m N K) (latFieldCutoff L m N K ω x) * f x

/-- Complex-exponential spectral expansion of the lattice torus UV-cutoff covariance. -/
theorem latCov_ofReal_eq_sum_latExp {L : ℝ} (hL : 0 < L) (m : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (K : ℕ) (x y : Fin N × Fin N) :
    (latCov L m N K x y : ℂ) =
      ∑ k ∈ latCutoffModes N K, ((latTorusEig L m N k)⁻¹ : ℂ) *
        (latExp N k x * starRingEnd ℂ (latExp N k y)) := by
  have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ k ∈ latCutoffModes N K, F (negMod N k) = ∑ k ∈ latCutoffModes N K, F k := fun F =>
    Finset.sum_nbij (negMod N) (fun _ hk => latCutoffModes_negMod hk)
      (fun a ha b hb h => by
        have := congrArg (negMod N) h
        rwa [negMod_negMod (Finset.mem_inter.mp ha).1, negMod_negMod (Finset.mem_inter.mp hb).1] at this)
      (fun k hk => ⟨negMod N k, latCutoffModes_negMod hk, negMod_negMod (Finset.mem_inter.mp hk).1⟩) (fun _ _ => rfl)
  have h2 : (2 : ℂ) * (latCov L m N K x y : ℂ) =
      (2 : ℂ) * ∑ k ∈ latCutoffModes N K, ((latTorusEig L m N k)⁻¹ : ℂ) * (latExp N k x * starRingEnd ℂ (latExp N k y)) := by
    unfold latCov; rw [Complex.ofReal_sum, two_mul, two_mul]
    conv_rhs => rhs; rw [← hneg]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [latTorusEig_negMod hL.ne' m N k, latExp_mul_conj, latExp_mul_conj]
    obtain ⟨q, hq⟩ := latPhase_negMod_add_sub hN k x y
    have hexp : Complex.exp (((latPhase N (negMod N k) x - latPhase N (negMod N k) y : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((latPhase N k x - latPhase N k y : ℝ) : ℂ) * Complex.I)) := by
      have h1 : (((latPhase N (negMod N k) x - latPhase N (negMod N k) y : ℝ) : ℂ) * Complex.I) =
          -(((latPhase N k x - latPhase N k y : ℝ) : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hR : latPhase N (negMod N k) x - latPhase N (negMod N k) y =
            -(latPhase N k x - latPhase N k y) + (q : ℝ) * (2 * Real.pi) := by linarith
        rw [hR]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_inv, ← mul_add, ← mul_add]
    congr 1; rw [Complex.ofReal_cos, Complex.cos]; field_simp; ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- Exact discrete Fourier-convolution representation of `N⁻⁴ ∑_{x,y} (latCov K x y)^n f(x) f(y)`. -/
theorem latCov_pow_sum_eq_convSum {L : ℝ} (hL : 0 < L) (m : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (K n : ℕ) (f : Fin N × Fin N → ℝ) :
    ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ *
      ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N, (latCov L m N K x y) ^ n * (f x * f y) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K),
        (∏ i : Fin n, (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2 := by
  have hC : ((((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ *
      ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N, (latCov L m N K x y) ^ n * (f x * f y) : ℝ) : ℂ) =
      ((∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K),
        (∏ i : Fin n, (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hprod_exp : ∀ (g : Fin n → ℤ × ℤ) (z : Fin N × Fin N),
        ∏ i : Fin n, latExp N (g i) z = latExp N (∑ i, g i) z := fun g z => by
      have : ∀ s : Finset (Fin n), ∏ i ∈ s, latExp N (g i) z = latExp N (∑ i ∈ s, g i) z := fun s => by
        induction s using Finset.induction_on with
        | empty => exact (latExp_zero N z).symm
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, latExp_add, ih]
      exact this Finset.univ
    have hpow : ∀ x y : Fin N × Fin N, ((latCov L m N K x y : ℂ)) ^ n =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K),
          (∏ i : Fin n, ((latTorusEig L m N (g i))⁻¹ : ℂ)) *
            (latExp N (∑ i, g i) x * starRingEnd ℂ (latExp N (∑ i, g i) y)) := fun x y => by
      rw [latCov_ofReal_eq_sum_latExp hL m hN K x y, Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_exp g x, ← map_prod, hprod_exp g y]
    simp_rw [hpow, Finset.sum_mul]
    have hswap : ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
          ∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K),
            (∏ i : Fin n, ((latTorusEig L m N (g i))⁻¹ : ℂ)) *
              (latExp N (∑ i, g i) x * starRingEnd ℂ (latExp N (∑ i, g i) y)) * ((f x : ℂ) * (f y : ℂ)) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K),
          ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
            (∏ i : Fin n, ((latTorusEig L m N (g i))⁻¹ : ℂ)) *
              (latExp N (∑ i, g i) x * starRingEnd ℂ (latExp N (∑ i, g i) y)) * ((f x : ℂ) * (f y : ℂ)) :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hnorm : (‖latFHat N f (∑ i, g i)‖ : ℂ) ^ 2 =
        latFHat N f (∑ i, g i) * starRingEnd ℂ (latFHat N f (∑ i, g i)) := by rw [mul_comm, Complex.conj_mul']
    rw [hnorm, latFHat, map_mul, Complex.conj_ofReal, map_sum]
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hpull : (((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹) *
        ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
          (∏ i : Fin n, ((latTorusEig L m N (g i))⁻¹ : ℂ)) *
            (latExp N (∑ i, g i) x * starRingEnd ℂ (latExp N (∑ i, g i) y)) * ((f x : ℂ) * (f y : ℂ)) =
        (∏ i : Fin n, ((latTorusEig L m N (g i))⁻¹ : ℂ)) *
          ((((N : ℂ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x : ℂ) * latExp N (∑ i, g i) x) *
            (((N : ℂ) ^ 2)⁻¹ * ∑ y : Fin N × Fin N, (f y : ℂ) * starRingEnd ℂ (latExp N (∑ i, g i) y))) := by
      have hre : ∀ a b c d : ℂ, a * ((b * c) * (b * d)) = (b * b) * (a * (c * d)) := fun _ _ _ _ => by ring
      rw [hre]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    exact hpull
  exact Complex.ofReal_injective hC

/-- Explicit `N`-independent UV convergence constant for lattice smeared `n`-th Wick powers. -/
def latWickConvConst (L m : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then (min ((L * m) ^ 2) 16)⁻¹
  else (n.factorial : ℝ) * (n : ℝ) * (min ((L * m) ^ 2) 16)⁻¹ ^ n *
    (∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + 1 / (2 * ((n - 1 : ℕ) : ℝ))))) ^ (n - 1)

theorem latWickConvConst_nonneg {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) (n : ℕ) :
    0 ≤ latWickConvConst L m n := by
  unfold latWickConvConst
  have hc : 0 < min ((L * m) ^ 2) 16 := lt_min (by positivity) (by norm_num)
  split_ifs
  · positivity
  · exact mul_nonneg (by positivity) (pow_nonneg (tsum_nonneg fun k => modeWeight_rpow_nonneg k _) _)

private lemma lat_modeWeight_ge_sq {K : ℕ} {k : ℤ × ℤ} (hk : k ∉ box2D K) :
    ((K + 1 : ℕ) : ℝ) ^ 2 ≤ modeWeight k := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
  have hcases : k.1 ≤ -((K + 1 : ℕ) : ℤ) ∨ ((K + 1 : ℕ) : ℤ) ≤ k.1 ∨
      k.2 ≤ -((K + 1 : ℕ) : ℤ) ∨ ((K + 1 : ℕ) : ℤ) ≤ k.2 := by omega
  unfold modeWeight
  rcases hcases with h | h | h | h
  · have hr : (k.1 : ℝ) ≤ -((K + 1 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.2 : ℝ)]
  · have hr : ((K + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.2 : ℝ)]
  · have hr : (k.2 : ℝ) ≤ -((K + 1 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.1 : ℝ)]
  · have hr : ((K + 1 : ℕ) : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.1 : ℝ)]

private lemma lat_exists_max_fin (d : ℕ) (f : Fin (d + 1) → ℝ) :
    ∃ i₀ : Fin (d + 1), ∀ i : Fin (d + 1), f i ≤ f i₀ := by
  induction d with
  | zero => exact ⟨0, fun i => by fin_cases i; exact le_rfl⟩
  | succ k ih =>
    obtain ⟨j₀, hj₀⟩ := ih (fun i => f i.succ)
    rcases le_total (f 0) (f j₀.succ) with h | h
    · exact ⟨j₀.succ, fun i => Fin.cases h (fun j => hj₀ j) i⟩
    · exact ⟨0, fun i => Fin.cases le_rfl (fun j => (hj₀ j).trans h) i⟩

private lemma lat_modeWeight_prod_bound (K₁ d : ℕ) (hd : 1 ≤ d)
    (g : Fin (d + 1) → ℤ × ℤ) (i₀ : Fin (d + 1))
    (hge_sq : ((K₁ : ℝ) + 1) ^ 2 ≤ modeWeight (g i₀))
    (himax : ∀ i : Fin (d + 1), modeWeight (g i) ≤ modeWeight (g i₀)) :
    ∏ i : Fin (d + 1), (modeWeight (g i))⁻¹ ≤
      ((K₁ : ℝ) + 1)⁻¹ * ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα : (0 : ℝ) < 1 / (2 * (d : ℝ)) := one_div_pos.mpr (mul_pos two_pos hd_pos)
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) + 1 := by positivity
  have hhalf1 : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) ≤ ((K₁ : ℝ) + 1)⁻¹ := by
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hK1_pos) hge_sq (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hsimp : (((K₁ : ℝ) + 1) ^ 2) ^ (-(1 / 2 : ℝ)) = ((K₁ : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK1_pos.le, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rwa [hsimp] at hle
  have hhalf2 : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) ≤
      ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 / (2 * (d : ℝ)))) := by
    have hconst : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) =
        ∏ _j : Fin d, (modeWeight (g i₀)) ^ (-(1 / (2 * (d : ℝ)))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (modeWeight_pos _).le]; congr 1; field_simp [hd_pos.ne']
    rw [hconst]
    exact Finset.prod_le_prod (fun _ _ => modeWeight_rpow_nonneg _ _) fun j _ =>
      Real.rpow_le_rpow_of_nonpos (modeWeight_pos _) (himax _) (neg_nonpos.mpr hα.le)
  rw [Fin.prod_univ_succAbove _ i₀,
    show (modeWeight (g i₀))⁻¹ = (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) * (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_add (modeWeight_pos _), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hhalf1 hhalf2 (modeWeight_rpow_nonneg _ _) (inv_nonneg.mpr hK1_pos.le))
    (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (modeWeight_pos _).le)).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_neg_one, ← Real.rpow_add (modeWeight_pos _)]; congr 1; ring

/-- **Uniform-in-`δ` `L²` tail bound for smeared lattice Wick powers:**
for EVERY `L > 0`, `m > 0`, `N ≥ 1`, `K₁ ≤ K₂`, `n ≥ 1`, and `f : Fin N × Fin N → ℝ`,
`E[(latWickSmeared L m N K₂ n f - latWickSmeared L m N K₁ n f)²] ≤
  L⁴ * latWickConvConst L m n * (N⁻² ∑_x (f x)²) * (K₁ + 1)⁻¹`. -/
theorem integral_latWickSmeared_sub_sq_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {n : ℕ} (hn : 1 ≤ n)
    (f : Fin N × Fin N → ℝ) :
    ∫ ω, (latWickSmeared L m N K₂ n f ω - latWickSmeared L m N K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
      L ^ 4 * latWickConvConst L m n * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) *
        ((K₁ : ℝ) + 1)⁻¹ := by
  have hmem_pt : ∀ M z (q : ℝ≥0∞), q ≠ ∞ →
      MemLp (fun ω => wickPoly n (latVar L m N M) (latFieldCutoff L m N M ω z)) q (gffMeasure 1 zero_lt_one) := fun M z q hq => by
    obtain ⟨C, hC, hb⟩ := wickPoly_bound n (latVar L m N M)
    have hcut_mem : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (fun ω => 1 + ∑ k ∈ latCutoffModes N M,
        |latModeCoeff L m N k * latBasis N k z| * |ω k|) r (gffMeasure 1 zero_lt_one) := fun r hr => by
      have hs : MemLp (fun ω : GFFSample => ∑ k ∈ latCutoffModes N M,
          |latModeCoeff L m N k * latBasis N k z| * |ω k|) r (gffMeasure 1 zero_lt_one) :=
        (memLp_finsetSum' (f := fun k (ω : GFFSample) => |latModeCoeff L m N k * latBasis N k z| * |ω k|)
          (latCutoffModes N M) fun k _ => ((memLp_gff_eval 1 zero_lt_one k r hr).norm).const_mul _).ae_eq
          (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
      exact (memLp_const (1 : ℝ)).add hs
    have hmeas : Measurable (fun ω => wickPoly n (latVar L m N M) (latFieldCutoff L m N M ω z)) :=
      (continuous_wickPoly n _).measurable.comp (Finset.measurable_sum _ fun k _ =>
        measurable_const.mul (measurable_pi_apply k))
    refine ((memLp_pow_of_memLp_all hcut_mem n q hq).const_mul C).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC))
    have htri : |latFieldCutoff L m N M ω z| ≤ ∑ k ∈ latCutoffModes N M, |latModeCoeff L m N k * latBasis N k z| * |ω k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul])
    linarith
  have hint_prod : ∀ M₁ M₂ x y, Integrable (fun ω =>
      wickPoly n (latVar L m N M₁) (latFieldCutoff L m N M₁ ω x) *
      wickPoly n (latVar L m N M₂) (latFieldCutoff L m N M₂ ω y)) (gffMeasure 1 zero_lt_one) := fun M₁ M₂ x y =>
    (hmem_pt M₁ x 2 (by simp)).integrable_mul (hmem_pt M₂ y 2 (by simp))
  have hinner : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      ∫ ω, latWickSmeared L m N M₁ n f ω * latWickSmeared L m N M₂ n f ω ∂gffMeasure 1 zero_lt_one =
        L ^ 4 * (n.factorial : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ *
          ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N, (latCov L m N M₁ x y) ^ n * (f x * f y)) := fun M₁ M₂ hM => by
    have hrew : (fun ω => latWickSmeared L m N M₁ n f ω * latWickSmeared L m N M₂ n f ω) =
        fun ω => (latSpacing L N) ^ 4 * ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
          (f x * f y) * (wickPoly n (latVar L m N M₁) (latFieldCutoff L m N M₁ ω x) *
            wickPoly n (latVar L m N M₂) (latFieldCutoff L m N M₂ ω y)) := funext fun ω => by
      unfold latWickSmeared
      rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun _ _ _ => by ring,
        ← pow_mul, show 2 * 2 = 4 by rfl, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew, integral_const_mul, integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => (hint_prod M₁ M₂ x y).const_mul _]
    have hstep : ∀ x : Fin N × Fin N,
        ∫ ω, ∑ y : Fin N × Fin N, (f x * f y) * (wickPoly n (latVar L m N M₁) (latFieldCutoff L m N M₁ ω x) *
            wickPoly n (latVar L m N M₂) (latFieldCutoff L m N M₂ ω y)) ∂gffMeasure 1 zero_lt_one =
        (n.factorial : ℝ) * ∑ y : Fin N × Fin N, (latCov L m N M₁ x y) ^ n * (f x * f y) := fun x => by
      rw [integral_finsetSum _ fun y _ => (hint_prod M₁ M₂ x y).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, integral_wickPoly_latFieldCutoff_mul hL hm hN hM n n x y]; simp; ring
    simp_rw [hstep, ← Finset.mul_sum]
    unfold latSpacing; rw [div_pow, div_eq_mul_inv]; ring
  have hsub_eq : ∫ ω, (latWickSmeared L m N K₂ n f ω - latWickSmeared L m N K₁ n f ω) ^ 2 ∂gffMeasure 1 zero_lt_one =
      L ^ 4 * (n.factorial : ℝ) *
        ∑ g ∈ Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₂) \
            Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₁),
          (∏ i : Fin n, (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2 := by
    have hsm_int : ∀ M₁ M₂, Integrable (fun ω => latWickSmeared L m N M₁ n f ω * latWickSmeared L m N M₂ n f ω)
        (gffMeasure 1 zero_lt_one) := fun M₁ M₂ => by
      have hrew : (fun ω => latWickSmeared L m N M₁ n f ω * latWickSmeared L m N M₂ n f ω) =
          fun ω => (latSpacing L N) ^ 4 * ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
            (f x * f y) * (wickPoly n (latVar L m N M₁) (latFieldCutoff L m N M₁ ω x) *
              wickPoly n (latVar L m N M₂) (latFieldCutoff L m N M₂ ω y)) := funext fun ω => by
        unfold latWickSmeared
        rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun _ _ _ => by ring,
          ← pow_mul, show 2 * 2 = 4 by rfl, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hrew]; exact (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
        (hint_prod M₁ M₂ x y).const_mul _).const_mul _
    have hexp : (fun ω => (latWickSmeared L m N K₂ n f ω - latWickSmeared L m N K₁ n f ω) ^ 2) =
        fun ω => (latWickSmeared L m N K₂ n f ω * latWickSmeared L m N K₂ n f ω -
          2 * (latWickSmeared L m N K₁ n f ω * latWickSmeared L m N K₂ n f ω)) +
          latWickSmeared L m N K₁ n f ω * latWickSmeared L m N K₁ n f ω := funext fun _ => by ring
    have h1 := integral_add ((hsm_int K₂ K₂).sub ((hsm_int K₁ K₂).const_mul 2)) (hsm_int K₁ K₁)
    have h2 := integral_sub (hsm_int K₂ K₂) ((hsm_int K₁ K₂).const_mul 2)
    simp only [Pi.sub_apply] at h1
    rw [hexp, h1, h2, integral_const_mul,
      hinner K₂ K₂ le_rfl, hinner K₁ K₂ hK, hinner K₁ K₁ le_rfl,
      latCov_pow_sum_eq_convSum hL m hN K₂ n f, latCov_pow_sum_eq_convSum hL m hN K₁ n f]
    have hsub : Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₁) ⊆
        Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₂) := fun g hg =>
      Fintype.mem_piFinset.mpr fun i => latCutoffModes_mono N hK (Fintype.mem_piFinset.mp hg i)
    rw [← Finset.sum_sdiff hsub]; ring
  rw [hsub_eq]
  let P₁ := Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₁)
  let P₂ := Fintype.piFinset (fun _ : Fin n => latCutoffModes N K₂)
  set c_m : ℝ := (min ((L * m) ^ 2) 16)⁻¹
  have hcm : 0 < c_m := inv_pos.mpr (lt_min (by positivity) (by norm_num))
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) + 1 := by positivity
  by_cases hn1 : n = 1
  · subst hn1
    have hconst : latWickConvConst L m 1 = c_m := by simp [latWickConvConst, c_m]
    rw [hconst, Nat.factorial_one, Nat.cast_one, mul_one]
    have himg : (P₂ \ P₁).image (fun g => g 0) = latCutoffModes N K₂ \ latCutoffModes N K₁ := by
      ext k; simp only [Finset.mem_image, Finset.mem_sdiff, Fintype.mem_piFinset, P₁, P₂]
      constructor
      · rintro ⟨g, ⟨hg2, hg1⟩, rfl⟩; exact ⟨hg2 0, fun hk => hg1 fun i => by fin_cases i; exact hk⟩
      · rintro ⟨hk2, hk1⟩; exact ⟨fun _ => k, ⟨fun _ => hk2, fun h => hk1 (h 0)⟩, rfl⟩
    have hsum_eq : ∑ g ∈ P₂ \ P₁, (∏ i : Fin 1, (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i : Fin 1, g i)‖ ^ 2 =
        ∑ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁, (latTorusEig L m N k)⁻¹ * ‖latFHat N f k‖ ^ 2 := by
      rw [← himg, Finset.sum_image (fun g₁ _ g₂ _ h => funext fun i => by fin_cases i; exact h)]
      exact Finset.sum_congr rfl fun g _ => by simp
    rw [hsum_eq]
    have hterm : ∀ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁,
        (latTorusEig L m N k)⁻¹ * ‖latFHat N f k‖ ^ 2 ≤ (c_m * ((K₁ : ℝ) + 1)⁻¹) * ‖latFHat N f k‖ ^ 2 := fun k hk => by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hkF : k ∈ latFreq2D N := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hk).1).1
      have hk_out : k ∉ box2D K₁ := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mpr ⟨hkF, h⟩)
      have hmw : (K₁ : ℝ) + 1 ≤ modeWeight k := by have hsq := lat_modeWeight_ge_sq hk_out; push_cast at hsq; nlinarith
      exact (latTorusEig_inv_le_modeWeight hL hm hN hkF).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hK1_pos hmw) hcm.le)
    have hbess : ∑ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁, ‖latFHat N f k‖ ^ 2 ≤
        ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 := by
      have h0 := lat_bessel_shift hN f (S := latCutoffModes N K₂ \ latCutoffModes N K₁)
        (Finset.sdiff_subset.trans Finset.inter_subset_left) (0, 0)
      simpa only [show ∀ k : ℤ × ℤ, k + (0, 0) = k from fun _ => add_zero _] using h0
    calc L ^ 4 * ∑ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁, (latTorusEig L m N k)⁻¹ * ‖latFHat N f k‖ ^ 2
        ≤ L ^ 4 * ∑ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁, (c_m * ((K₁ : ℝ) + 1)⁻¹) * ‖latFHat N f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = L ^ 4 * (c_m * ((K₁ : ℝ) + 1)⁻¹) * ∑ k ∈ latCutoffModes N K₂ \ latCutoffModes N K₁, ‖latFHat N f k‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ L ^ 4 * (c_m * ((K₁ : ℝ) + 1)⁻¹) * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) :=
          mul_le_mul_of_nonneg_left hbess (by positivity)
      _ = L ^ 4 * c_m * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by ring
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd1 : 1 ≤ d := by omega
    set α : ℝ := 1 / (2 * (d : ℝ))
    have hα : 0 < α := one_div_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hd1))
    set Sα : ℝ := ∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + α))
    have hSα_sum : Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-(1 + α))) := summable_modeWeight_rpow (by linarith)
    have hconst : latWickConvConst L m (d + 1) =
        ((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d := by
      unfold latWickConvConst; rw [if_neg (by omega)]; rfl
    rw [hconst]
    have hslice : ∀ i₀ : Fin (d + 1),
        ∑ g ∈ P₂, (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2 ≤
          Sα ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) := fun i₀ => by
      let e : (Fin (d + 1) → ℤ × ℤ) ≃ (ℤ × ℤ) × (Fin d → ℤ × ℤ) :=
        { toFun := fun g => (g i₀, fun j => g (i₀.succAbove j))
          invFun := fun p => Fin.insertNth (α := fun _ => ℤ × ℤ) i₀ p.1 p.2
          left_inv := fun g => funext fun i => by
            by_cases hi : i = i₀
            · rw [hi]; exact Fin.insertNth_apply_same (α := fun _ => ℤ × ℤ) i₀ _ _
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              exact Fin.insertNth_apply_succAbove (α := fun _ => ℤ × ℤ) i₀ _ _ j
          right_inv := fun ⟨k, h⟩ => Prod.ext (Fin.insertNth_apply_same (α := fun _ => ℤ × ℤ) i₀ k h)
            (funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => ℤ × ℤ) i₀ k h j) }
      have hbij : ∑ g ∈ P₂, (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2 =
          ∑ h ∈ Fintype.piFinset (fun _ : Fin d => latCutoffModes N K₂),
            (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) *
              ∑ k ∈ latCutoffModes N K₂, ‖latFHat N f (k + ∑ j : Fin d, h j)‖ ^ 2 := by
        rw [show ∑ h ∈ Fintype.piFinset (fun _ : Fin d => latCutoffModes N K₂),
              (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) * ∑ k ∈ latCutoffModes N K₂, ‖latFHat N f (k + ∑ j : Fin d, h j)‖ ^ 2 =
            ∑ p ∈ latCutoffModes N K₂ ×ˢ Fintype.piFinset (fun _ : Fin d => latCutoffModes N K₂),
              (∏ j : Fin d, (modeWeight (p.2 j)) ^ (-(1 + α))) * ‖latFHat N f (p.1 + ∑ j : Fin d, p.2 j)‖ ^ 2 by
          rw [Finset.sum_product_right]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _]
        refine Finset.sum_nbij e.toFun
          (fun g hg => Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hg i₀,
            Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hg (i₀.succAbove j)⟩)
          (fun _ _ _ _ h => e.injective h)
          (fun p hp => by
            rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
            refine ⟨e.symm p, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_), e.apply_symm_apply p⟩
            by_cases hi : i = i₀
            · subst hi; simpa [e] using hp.1
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simpa [e] using hp.2 j)
          (fun g _ => by simp only [e, Fin.sum_univ_succAbove _ i₀])
      rw [hbij]
      calc ∑ h ∈ Fintype.piFinset (fun _ : Fin d => latCutoffModes N K₂),
              (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) *
                ∑ k ∈ latCutoffModes N K₂, ‖latFHat N f (k + ∑ j : Fin d, h j)‖ ^ 2
          ≤ ∑ h ∈ Fintype.piFinset (fun _ : Fin d => latCutoffModes N K₂),
              (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
              (lat_bessel_shift hN f Finset.inter_subset_left _) (Finset.prod_nonneg fun _ _ => modeWeight_rpow_nonneg _ _)
        _ = (∑ k ∈ latCutoffModes N K₂, (modeWeight k) ^ (-(1 + α))) ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) := by
            rw [← Finset.sum_mul, Finset.sum_pow']
        _ ≤ Sα ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => modeWeight_rpow_nonneg _ _)
              (hSα_sum.sum_le_tsum _ fun k _ => modeWeight_rpow_nonneg k _) d) (by positivity)
    have hpt : ∀ g ∈ P₂ \ P₁,
        (∏ i : Fin (d + 1), (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2 ≤
          (c_m ^ (d + 1) * ((K₁ : ℝ) + 1)⁻¹) * ∑ i₀ : Fin (d + 1),
            (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2 := fun g hg => by
      have hg2 : ∀ i, g i ∈ latCutoffModes N K₂ := Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hg).1
      have hg1 : g ∉ P₁ := (Finset.mem_sdiff.mp hg).2
      have hex : ∃ j₀ : Fin (d + 1), g j₀ ∉ box2D K₁ := by
        by_contra h; push Not at h
        exact hg1 (Fintype.mem_piFinset.mpr fun i => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hg2 i)).1, h i⟩)
      obtain ⟨j₀, hj₀⟩ := hex; obtain ⟨i₀, himax⟩ := lat_exists_max_fin d (fun i => modeWeight (g i))
      have hge_sq : ((K₁ : ℝ) + 1) ^ 2 ≤ modeWeight (g i₀) := by
        have h1 := lat_modeWeight_ge_sq hj₀; rw [Nat.cast_add, Nat.cast_one] at h1; exact h1.trans (himax j₀)
      have hprod_eig : ∏ i : Fin (d + 1), (latTorusEig L m N (g i))⁻¹ ≤
          c_m ^ (d + 1) * ∏ i : Fin (d + 1), (modeWeight (g i))⁻¹ := by
        have hle := Finset.prod_le_prod (s := Finset.univ)
          (fun i _ => inv_nonneg.mpr (latTorusEig_pos hL hm N (g i)).le)
          (fun i _ => latTorusEig_inv_le_modeWeight hL hm hN (Finset.mem_inter.mp (hg2 i)).1)
        rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      have h0 : ∏ i : Fin (d + 1), (latTorusEig L m N (g i))⁻¹ ≤
          (c_m ^ (d + 1) * ((K₁ : ℝ) + 1)⁻¹) * ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α)) := by
        rw [mul_assoc]; exact hprod_eig.trans (mul_le_mul_of_nonneg_left (lat_modeWeight_prod_bound K₁ d hd1 g i₀ hge_sq himax) (by positivity))
      have h1 := mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖latFHat N f (∑ i, g i)‖)
      rw [mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i' : Fin (d + 1) =>
        (∏ j : Fin d, (modeWeight (g (i'.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2)
        (fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => modeWeight_rpow_nonneg _ _) (sq_nonneg _))
        (Finset.mem_univ i₀)) (by positivity))
    have htot : ∑ g ∈ P₂ \ P₁, (∏ i : Fin (d + 1), (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2 ≤
        ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
      calc ∑ g ∈ P₂ \ P₁, (∏ i : Fin (d + 1), (latTorusEig L m N (g i))⁻¹) * ‖latFHat N f (∑ i, g i)‖ ^ 2
          ≤ (c_m ^ (d + 1) * ((K₁ : ℝ) + 1)⁻¹) * ∑ i₀ : Fin (d + 1), ∑ g ∈ P₂ \ P₁,
              (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2 :=
            (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
        _ ≤ (c_m ^ (d + 1) * ((K₁ : ℝ) + 1)⁻¹) * ∑ i₀ : Fin (d + 1), ∑ g ∈ P₂,
              (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖latFHat N f (∑ i, g i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              Finset.sdiff_subset fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => modeWeight_rpow_nonneg _ _) (sq_nonneg _)) (by positivity)
        _ ≤ (c_m ^ (d + 1) * ((K₁ : ℝ) + 1)⁻¹) * ∑ _i₀ : Fin (d + 1), (Sα ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₀ _ => hslice i₀) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)

end

end SymmetryPhysics.QFT2D.Phi42D
