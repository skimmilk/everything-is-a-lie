/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopolePolymerBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Large-`β` Monopole Polymer Gas: Pointwise Log-Lower Bound on `Λ_N`

Combines the connected-component factorization (`MonopolePolymerDecomp.lean`), the exact 4-case
zero-leakage local spanning surfaces (`MonopoleLocalPoincare.lean`), the volume-uniform KP and
curvature bounds (`MonopolePolymerBounds.lean`), and the holomorphic KP log-Hessian theorem
(`MonopoleLogHessian.lean`) on the free-boundary 4D box `Λ_N = [0, N - 1]^4` (`N ≥ 2`,
`H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`) to prove:

`monopoleGasF_pointwise_log_lower_bound`: for universal `β ≥ 170` (independent of `N, q, S`)
and every `φ : W3 (isoL N)`,
`-q² ‖B_J‖₂² ≤ ½ (log F(φ + φ_*) + log F(-φ + φ_*)) - log F(φ)`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

section PointwiseLogBound

/-- **Pointwise Monopole-Gas Log-Lower Bound at Universal `β ≥ 170`:**
For every `N ≥ 2`, `β ≥ 170`, integer charge `q : ℤ`, integer spanning surface `S`, and EVERY
dual Gaussian field `φ : W3 (isoL N)`,
`-q² ‖B_J‖₂² ≤ ½ (log F(φ + φ_*) + log F(-φ + φ_*)) - log F(φ)`. -/
theorem monopoleGasF_pointwise_log_lower_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (q : ℤ) (S : BCochain ℤ (isoL N) 2) (φ : W3 (isoL N)) :
    -((q : ℝ) ^ 2 * bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))) ≤
      (1 / 2 : ℝ) * (Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (φ + monopolePhaseVec (isoL N) q S)) +
        Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (-φ + monopolePhaseVec (isoL N) q S))) -
      Real.log (monopoleGasF (isoL N) (monopoleAlpha β) φ) := by
  let α := monopoleAlpha β
  have hα62 : 62 ≤ α := by
    have hpi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    unfold α monopoleAlpha; nlinarith
  have hαPos : 0 < α := by linarith
  let B := spinWaveField2 (isoL N) (fun p => (S p : ℝ))
  let φs := monopolePhaseVec (isoL N) q S
  let E (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))
  let θ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp
  let δ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ :=
    2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B
  let w (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - t * δ γ ρ)
  let w' (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - t * δ γ ρ))
  let w'' (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - t * δ γ ρ))
  let u (γ : Polymer3 N) : ℝ := ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ)
  let v (γ : Polymer3 N) : ℝ := polyCurv hN α q B γ
  have hSumU : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ)) := fun γ => summable_supp3_weight hαPos γ
  have hSumV : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2) := fun γ =>
    summable_polyCurv hN (by linarith) q B γ
  have hSumD : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * |δ γ ρ|) := fun γ => by
    refine ((hSumU γ).add (hSumV γ)).of_nonneg_of_le (fun _ => by positivity) fun ρ => ?_
    have h1 : |δ γ ρ| ≤ 1 + (δ γ ρ) ^ 2 := by nlinarith [sq_nonneg (|δ γ ρ| - 1), sq_abs (δ γ ρ)]
    have hE := (Real.exp_pos (-α * E γ ρ)).le
    nlinarith
  have hw1 : ∀ t : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun s => w s γ) (w' t γ) t := fun t γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - s * δ γ ρ))
          (Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun s => θ γ ρ - s * δ γ ρ) (-δ γ ρ) y :=
        ((hasDerivAt_const y (θ γ ρ)).fun_sub ((hasDerivAt_id y).mul_const (δ γ ρ))).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos _).comp y hArg).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - (0 : ℝ) * δ γ ρ)) :=
      (hSumU γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact hasDerivAt_tsum (hSumD γ) hD hB hS0 t
  have hw2 : ∀ t : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun s => w' s γ) (w'' t γ) t := fun t γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - s * δ γ ρ)))
          (Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun s => θ γ ρ - s * δ γ ρ) (-δ γ ρ) y :=
        ((hasDerivAt_const y (θ γ ρ)).fun_sub ((hasDerivAt_id y).mul_const (δ γ ρ))).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_sin _).comp y hArg).const_mul (δ γ ρ)).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - (0 : ℝ) * δ γ ρ))) :=
      (hSumD γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    exact hasDerivAt_tsum (hSumV γ) hD hB hS0 t
  have hb0 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w t γ| ≤ u γ := fun t γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - t * δ γ ρ)‖ ≤ Real.exp (-α * E γ ρ) := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact (norm_tsum_le_tsum_norm ((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumU γ))
  have hb1 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w' t γ| ≤ Real.sqrt (u γ * v γ) := fun t γ => by
    have hDle : |w' t γ| ≤ ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ| := by
      have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - t * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
      exact (norm_tsum_le_tsum_norm ((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
        (((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumD γ))
    have hAMGM : ∀ r : ℝ, 0 < r → (∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ|) ≤ (1 / (2 * r)) * u γ + (r / 2) * v γ := fun r hr => by
      dsimp only [u, v, polyCurv]
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((hSumU γ).mul_left (1 / (2 * r))).tsum_add ((hSumV γ).mul_left (r / 2))]
      refine (hSumD γ).tsum_le_tsum (fun ρ => ?_) (((hSumU γ).mul_left _).add ((hSumV γ).mul_left _))
      have h1 : |δ γ ρ| ≤ (1 / (2 * r)) + (r / 2) * (δ γ ρ) ^ 2 := by
        have hSq : 0 ≤ (1 - r * |δ γ ρ|) ^ 2 := sq_nonneg _
        have h2r : 0 < 2 * r := by linarith
        have hAbs : |δ γ ρ| ^ 2 = (δ γ ρ) ^ 2 := sq_abs _
        have hMul : 2 * r * |δ γ ρ| ≤ 1 + r ^ 2 * (δ γ ρ) ^ 2 := by nlinarith [hSq, hAbs]
        have hDiv : |δ γ ρ| ≤ (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) := by
          rw [le_div_iff₀ h2r]; linarith
        have hEq : (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) = 1 / (2 * r) + (r / 2) * (δ γ ρ) ^ 2 := by
          field_simp [hr.ne']
        linarith
      have hE := (Real.exp_pos (-α * E γ ρ)).le
      nlinarith
    have hu0 : 0 ≤ u γ := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hv0 : 0 ≤ v γ := tsum_nonneg fun _ => by positivity
    by_cases hvZero : v γ = 0
    · rw [hvZero, mul_zero, Real.sqrt_zero]
      by_contra hGt; push Not at hGt
      have h1 := hAMGM (u γ / |w' t γ| + 1) (by positivity)
      rw [hvZero, mul_zero, add_zero] at h1
      have h2 := hDle.trans h1
      have hden : 0 < 2 * (u γ / |w' t γ| + 1) := by positivity
      have h3 : |w' t γ| * (2 * (u γ / |w' t γ| + 1)) ≤ u γ := by
        have h2' : |w' t γ| ≤ u γ / (2 * (u γ / |w' t γ| + 1)) := by
          rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using h2
        exact (le_div_iff₀ hden).mp h2'
      have h4 : |w' t γ| * (u γ / |w' t γ|) = u γ := mul_div_cancel₀ _ (by linarith)
      nlinarith
    · have hvPos : 0 < v γ := lt_of_le_of_ne hv0 (Ne.symm hvZero)
      by_cases huZero : u γ = 0
      · have hAll0 : ∀ ρ : Supp3 γ, Real.exp (-α * E γ ρ) = 0 := fun ρ =>
          le_antisymm (huZero ▸ (hSumU γ).le_tsum ρ fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
        have h0 : w' t γ = 0 :=
          (tsum_congr fun ρ => by rw [hAll0 ρ, zero_mul]).trans tsum_zero
        rw [h0, abs_zero]; exact Real.sqrt_nonneg _
      · have huPos : 0 < u γ := lt_of_le_of_ne hu0 (Ne.symm huZero)
        have h1 := hAMGM (Real.sqrt (u γ / v γ)) (Real.sqrt_pos.mpr (div_pos huPos hvPos))
        have hEq : (1 / (2 * Real.sqrt (u γ / v γ))) * u γ + (Real.sqrt (u γ / v γ) / 2) * v γ = Real.sqrt (u γ * v γ) := by
          rw [Real.sqrt_div huPos.le, Real.sqrt_mul huPos.le]
          have hsu : 0 < Real.sqrt (u γ) := Real.sqrt_pos.mpr huPos
          have hsv : 0 < Real.sqrt (v γ) := Real.sqrt_pos.mpr hvPos
          field_simp [hsu.ne', hsv.ne']
          nlinarith [Real.sq_sqrt huPos.le, Real.sq_sqrt hvPos.le]
        exact hDle.trans (h1.trans_eq hEq)
  have hb2 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w'' t γ| ≤ v γ := fun t γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - t * δ γ ρ))‖ ≤
        Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    exact (norm_tsum_le_tsum_norm ((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumV γ))
  have hw0 : w 0 = polyAct α φ := funext fun γ => tsum_congr fun ρ => by simp [E, θ]
  have hw1Eq : w 1 = polyAct α (φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    let ρK : K3 N := ⟨ρ.1, ρ.2.1⟩
    have hPh := monopolePhase_eq_of_bd2_eq (isoL N) q S ρK (localSpanningSurface hN γ ρ.1)
      (bd_localSpanningSurface hN γ ρ.2.1 fun c hne => (ρ.2.2 c).mp hne)
    have hIntDot : bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) (fun p => (S p : ℝ)) =
        (bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) := by
      unfold bDot; push_cast; rfl
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (φ + φs).1.ofLp =
        bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp + inner ℝ (intToW3 ρK) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3, ρK]; ring
    rw [hDotAdd, hPh, hIntDot, mul_add]
    have hArg : 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp +
        2 * Real.pi * ((q : ℝ) * ((bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) -
          bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B)) =
        (θ γ ρ - 1 * δ γ ρ) + ((q * bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, δ]; push_cast; ring
    rw [hArg, Real.cos_add_int_mul_two_pi]
  have hwNeg1Eq : w (-1) = polyAct α (-φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    let ρK : K3 N := ⟨ρ.1, ρ.2.1⟩
    have hPh := monopolePhase_eq_of_bd2_eq (isoL N) q S ρK (localSpanningSurface hN γ ρ.1)
      (bd_localSpanningSurface hN γ ρ.2.1 fun c hne => (ρ.2.2 c).mp hne)
    have hIntDot : bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) (fun p => (S p : ℝ)) =
        (bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) := by
      unfold bDot; push_cast; rfl
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (-φ + φs).1.ofLp =
        -bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp + inner ℝ (intToW3 ρK) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3, ρK]; ring
    rw [hDotAdd, hPh, hIntDot, mul_add]
    have hArg : 2 * Real.pi * (-bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp) +
        2 * Real.pi * ((q : ℝ) * ((bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) -
          bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B)) =
        -(θ γ ρ - (-1) * δ γ ρ) + ((q * bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, δ]; push_cast; ring
    rw [hArg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hLog := even_log_polymerZR_lower_bound (incompat := @incompat3 N)
    (incompat3_refl hN) (fun _ _ => incompat3_symm)
    (Λ := Finset.univ) (u := u) (v := v) (a := fun γ => (γ.1.card : ℝ)) (w := w) (w' := w') (w'' := w'')
    (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
    (fun _ _ => tsum_nonneg fun _ => by positivity)
    (koteckyPreiss_monopole (by linarith))
    (fun t _ γ _ => hw1 t γ) (fun t _ γ _ => hw2 t γ)
    (fun t _ γ _ => hb0 t γ) (fun t _ γ _ => hb1 t γ) (fun t _ γ _ => hb2 t γ)
  rw [hw0, hw1Eq, hwNeg1Eq, ← monopoleGasF_eq_polymerZR hN hαPos φ,
    ← monopoleGasF_eq_polymerZR hN hαPos (φ + φs),
    ← monopoleGasF_eq_polymerZR hN hαPos (-φ + φs)] at hLog
  have hCurv := sum_exp_mul_polyCurv_le hN hα62 q B
  linarith

end PointwiseLogBound

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
