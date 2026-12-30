/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNCharactersAndGeometry
import SymmetryPhysics.LatticeGauge.U1Deconfinement.GinibreU1

/-!
# `ℤ_N` Dirac-Comb Laplace Concentration on `U1Torus ι`

Establishes the ferromagnetic `N`-fold Dirac-comb kernel `expCosComb1 N M θ = exp(M cos(N θ))`
and proves multi-dimensional Laplace concentration (`tendsto_expCosComb_u1Torus`) onto the
`ℤ_N`-sublattice `(2π / N) (ZMod N)^ι ⊂ U1Torus ι`, bridging compact `U(1)` Ginibre `G₂`
to discrete `ℤ_N` spin and lattice gauge models.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real ENNReal
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-- Canonical additive embedding `a ↦ 2π a / N mod 2πℤ` of `ZMod N` into `U1`. -/
def znToU1 (N : ℕ) (a : ZMod N) : U1 := (znAngle N a : U1)

lemma znToU1_zero (N : ℕ) [NeZero N] : znToU1 N 0 = 0 := by
  simp [znToU1, znAngle_zero]

lemma u1Char_znToU1 (N : ℕ) [NeZero N] (q : ℤ) (a : ZMod N) :
    u1Char q (znToU1 N a) = znChar N ((q : ZMod N) * a) := by
  unfold znToU1
  rw [u1Char_coe]
  have hMod : ((q : ZMod N) * a) = (((q * (a.val : ℤ) : ℤ) : ZMod N)) := by simp
  rw [hMod]
  set m : ℤ := q * (a.val : ℤ)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNneZ : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
  have hnn : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m hNneZ
  have hToNat : (((m % (N : ℤ)).toNat : ℕ) : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hnn
  have hZ : (m : ZMod N) = (((m % (N : ℤ)).toNat : ℕ) : ZMod N) := by
    rw [← Int.cast_natCast, hToNat, ZMod.intCast_mod]
  have hDivZ : m = (N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ) := (Int.mul_ediv_add_emod m (N : ℤ)).symm
  have hDiv : (m : ℝ) = (N : ℝ) * ((m / (N : ℤ) : ℤ) : ℝ) + (((m % (N : ℤ)).toNat : ℕ) : ℝ) := by
    have h1 : m = (N : ℤ) * (m / (N : ℤ)) + (((m % (N : ℤ)).toNat : ℕ) : ℤ) := by
      rw [hToNat]; exact hDivZ
    exact_mod_cast h1
  have hEq : 2 * Real.pi * (m : ℝ) / (N : ℝ) =
      2 * Real.pi * (((m % (N : ℤ)).toNat : ℕ) : ℝ) / (N : ℝ) +
        ((m / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    field_simp [hNne]; linarith
  have h1 : znChar N (m : ZMod N) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    rw [hZ, znChar_eq_exp_nat, hEq, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hMul : Complex.I * (((m / (N : ℤ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        ((m / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, hMul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1]; congr 1; unfold znAngle; simp only [m]; push_cast; ring

lemma u1Cos_znToU1 (N : ℕ) [NeZero N] (a : ZMod N) : u1Cos (znToU1 N a) = znCos N a := by
  unfold u1Cos; rw [u1Char_znToU1, Int.cast_one, one_mul, znChar_re]
lemma u1TorusChar_znToU1 {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N] (k : ι → ℤ) (a : ι → ZMod N) :
    u1TorusChar k (fun i => znToU1 N (a i)) = znChar N (∑ i : ι, (k i : ZMod N) * a i) := by
  unfold u1TorusChar; rw [znChar_sum]; exact Finset.prod_congr rfl fun i _ => u1Char_znToU1 N (k i) (a i)
lemma u1TorusCos_znToU1 {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N] (k : ι → ℤ) (a : ι → ZMod N) :
    u1TorusCos k (fun i => znToU1 N (a i)) = znCos N (∑ i : ι, (k i : ZMod N) * a i) := by
  unfold u1TorusCos; rw [u1TorusChar_znToU1, znChar_re]
lemma u1Cos_linear_znToU1 {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (c : ι → ℤ) (a : ι → ZMod N) :
    u1Cos (∑ i : ι, (c i) • znToU1 N (a i)) = znCos N (∑ i : ι, (c i : ZMod N) * a i) := by
  have hChar : u1Char 1 (∑ i : ι, (c i) • znToU1 N (a i)) = u1TorusChar c (fun i => znToU1 N (a i)) := by
    unfold u1TorusChar
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, u1Char_add, ih, u1Char_zsmul, one_mul]
  unfold u1Cos; rw [hChar, ← u1TorusCos, u1TorusCos_znToU1]

/-- Ferromagnetic `N`-fold Dirac-comb kernel `exp(M cos(N θ))` on `U1`. -/
def expCosComb1 (N M : ℕ) (θ : U1) : ℝ := Real.exp ((M : ℝ) * u1Cos (N • θ))
lemma continuous_expCosComb1 (N M : ℕ) : Continuous (expCosComb1 N M) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_nsmul N)))
lemma expCosComb1_pos (N M : ℕ) (θ : U1) : 0 < expCosComb1 N M θ := Real.exp_pos _
lemma expCosComb1_coe (N M : ℕ) (φ : ℝ) :
    expCosComb1 N M (φ : U1) = Real.exp ((M : ℝ) * Real.cos ((N : ℝ) * φ)) := by
  unfold expCosComb1
  rw [show N • (φ : U1) = (((N : ℝ) * φ : ℝ) : U1) by rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul], u1Cos_coe]

lemma integral_expCosComb1_pos (N M : ℕ) : 0 < ∫ θ : U1, expCosComb1 N M θ ∂u1HaarMeasure := by
  have hCont := continuous_expCosComb1 N M
  obtain ⟨θ₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  exact lt_of_lt_of_le (expCosComb1_pos N M θ₀)
    ((by simp : expCosComb1 N M θ₀ = ∫ _θ : U1, expCosComb1 N M θ₀ ∂u1HaarMeasure) ▸
      integral_mono (integrable_const _) (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun θ => hMin (Set.mem_univ θ))

lemma expCosComb1_integral_split (N M : ℕ) [NeZero N] (f : U1 → ℝ) (hf : Continuous f) :
    ∫ θ : U1, f θ * expCosComb1 N M θ ∂u1HaarMeasure =
      (N : ℝ)⁻¹ * ∑ a : ZMod N,
        ((2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
          f ((znAngle N a + u / (N : ℝ) : ℝ) : U1) * Real.exp ((M : ℝ) * Real.cos u)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let g : ℝ → ℝ := fun φ => f (φ : U1) * Real.exp ((M : ℝ) * Real.cos ((N : ℝ) * φ))
  have hgCont : Continuous g :=
    (hf.comp QuotientAddGroup.continuous_mk).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hgPer : Function.Periodic g (2 * Real.pi) := fun φ => by
    dsimp only [g]
    have hU : ((φ + 2 * Real.pi : ℝ) : U1) = (φ : U1) := by simp
    have hCos : Real.cos ((N : ℝ) * (φ + 2 * Real.pi)) = Real.cos ((N : ℝ) * φ) := by
      rw [mul_add, Real.cos_add_nat_mul_two_pi]
    rw [hU, hCos]
  rw [integral_u1Haar_eq_interval, smul_eq_mul]
  have hShift : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ : U1) * expCosComb1 N M (φ : U1) =
      ∫ φ in (-Real.pi / (N : ℝ))..(2 * Real.pi - Real.pi / (N : ℝ)), g φ := by
    have hCongr : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ : U1) * expCosComb1 N M (φ : U1) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ :=
      intervalIntegral.integral_congr fun φ _ => by simp [g, expCosComb1_coe]
    rw [hCongr]
    have hPerEq := hgPer.intervalIntegral_add_eq (-Real.pi / (N : ℝ)) 0
    rw [zero_add] at hPerEq
    have hEnd : -Real.pi / (N : ℝ) + 2 * Real.pi = 2 * Real.pi - Real.pi / (N : ℝ) := by ring
    rw [hEnd] at hPerEq
    exact hPerEq.symm
  rw [hShift]
  let pt : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / (N : ℝ)
  have hSplit : ∫ φ in pt 0..pt N, g φ =
      ∑ k ∈ Finset.range N, ∫ φ in pt k..pt (k + 1), g φ :=
    (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      hgCont.intervalIntegrable _ _).symm
  have hPt0 : pt 0 = -Real.pi / (N : ℝ) := by simp [pt, neg_div]
  have hPtN : pt N = 2 * Real.pi - Real.pi / (N : ℝ) := by
    simp only [pt]; rw [mul_div_cancel_right₀ _ hNne]
  rw [← hPt0, ← hPtN, hSplit]
  have hEach : ∀ k ∈ Finset.range N,
      ∫ φ in pt k..pt (k + 1), g φ =
        (N : ℝ)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
          f ((2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ) : ℝ) : U1) *
            Real.exp ((M : ℝ) * Real.cos u) := fun k _ => by
    have hInv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hNne
    have hComp := intervalIntegral.integral_comp_mul_add (a := -Real.pi) (b := Real.pi)
      (c := (N : ℝ)⁻¹) (d := 2 * Real.pi * (k : ℝ) / (N : ℝ)) (f := g) hInv
    have hLo : (N : ℝ)⁻¹ * (-Real.pi) + 2 * Real.pi * (k : ℝ) / (N : ℝ) = pt k := by
      simp [pt]; ring
    have hHi : (N : ℝ)⁻¹ * Real.pi + 2 * Real.pi * (k : ℝ) / (N : ℝ) = pt (k + 1) := by
      simp [pt]; ring
    rw [hLo, hHi, smul_eq_mul, inv_inv] at hComp
    have hEqInt : ∫ u in (-Real.pi)..Real.pi, g ((N : ℝ)⁻¹ * u + 2 * Real.pi * (k : ℝ) / (N : ℝ)) =
        ∫ u in (-Real.pi)..Real.pi,
          f ((2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ) : ℝ) : U1) *
            Real.exp ((M : ℝ) * Real.cos u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [g]
      have hArg : (N : ℝ)⁻¹ * u + 2 * Real.pi * (k : ℝ) / (N : ℝ) =
          2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ) := by ring
      have hCos : Real.cos ((N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ))) =
          Real.cos u := by
        have hM : (N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ)) =
            u + (k : ℝ) * (2 * Real.pi) := by field_simp [hNne]; ring
        rw [hM, Real.cos_add_nat_mul_two_pi]
      rw [hArg, hCos]
    rw [hEqInt] at hComp
    have hRes := congrArg (fun t => (N : ℝ)⁻¹ * t) hComp
    rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul] at hRes
    exact hRes.symm
  rw [Finset.sum_congr rfl hEach, ← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => 1 / (2 * Real.pi) * ((N : ℝ)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
      f ((2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ) : ℝ) : U1) *
        Real.exp ((M : ℝ) * Real.cos u)))]
  rw [← Equiv.sum_comp (ZMod.finEquiv N).toEquiv.symm
    (fun k : Fin N => 1 / (2 * Real.pi) * ((N : ℝ)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
      f ((2 * Real.pi * (k : ℝ) / (N : ℝ) + u / (N : ℝ) : ℝ) : U1) *
        Real.exp ((M : ℝ) * Real.cos u)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hVal : (((ZMod.finEquiv N).toEquiv.symm a : Fin N) : ℕ) = a.val := by
    cases N with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl
  unfold znAngle; simp only [one_div, hVal]; ring

lemma integral_expCosComb1_eq_single (N M : ℕ) [NeZero N] :
    ∫ θ : U1, expCosComb1 N M θ ∂u1HaarMeasure =
      (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := by
  have h := expCosComb1_integral_split N M (fun _ => 1) continuous_const
  simp only [one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [h, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

/-- Exponential concentration of `exp(M cos u) / ∫_{-π}^π exp(M cos)` around `u = 0`. -/
lemma tendsto_laplace_cos_tail {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    Tendsto (fun M : ℕ =>
      (Real.exp ((M : ℝ) * Real.cos δ)) /
        (∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u))) atTop (nhds 0) := by
  have hHalf0 : 0 < δ / 2 := by linarith
  have hHalfLt : δ / 2 < δ := by linarith
  have hGap : 0 < Real.cos (δ / 2) - Real.cos δ := by
    have hlt := Real.strictAntiOn_cos ⟨hHalf0.le, by linarith⟩ ⟨hδ0.le, hδpi.le⟩ hHalfLt
    linarith
  have hDenLB : ∀ M : ℕ, δ * Real.exp ((M : ℝ) * Real.cos (δ / 2)) ≤
      ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := fun M => by
    have hCont : Continuous (fun u : ℝ => Real.exp ((M : ℝ) * Real.cos u)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    have hSub : ∫ u in (-(δ / 2))..(δ / 2), Real.exp ((M : ℝ) * Real.cos u) ≤
        ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hCont.intervalIntegrable (μ := volume) (-Real.pi) (-(δ / 2)))
        (hCont.intervalIntegrable (μ := volume) (-(δ / 2)) Real.pi)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hCont.intervalIntegrable (μ := volume) (-(δ / 2)) (δ / 2))
        (hCont.intervalIntegrable (μ := volume) (δ / 2) Real.pi)
      have hA : 0 ≤ ∫ u in (-Real.pi)..(-(δ / 2)), Real.exp ((M : ℝ) * Real.cos u) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      have hB : 0 ≤ ∫ u in (δ / 2)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      linarith
    have hConst : δ * Real.exp ((M : ℝ) * Real.cos (δ / 2)) ≤
        ∫ u in (-(δ / 2))..(δ / 2), Real.exp ((M : ℝ) * Real.cos u) := by
      have hEq : δ * Real.exp ((M : ℝ) * Real.cos (δ / 2)) =
          ∫ _u in (-(δ / 2))..(δ / 2), Real.exp ((M : ℝ) * Real.cos (δ / 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hEq]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hCont.intervalIntegrable _ _) fun u hu => ?_
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
      rw [← Real.cos_abs u]
      have habs : |u| ≤ δ / 2 := abs_le.mpr ⟨hu.1, hu.2⟩
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, by linarith⟩ ⟨hHalf0.le, by linarith⟩ habs
    exact hConst.trans hSub
  have hRatio : ∀ M : ℕ, (Real.exp ((M : ℝ) * Real.cos δ)) /
        (∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u)) ≤
      δ⁻¹ * (Real.exp (-(Real.cos (δ / 2) - Real.cos δ))) ^ M := fun M => by
    calc _ ≤ Real.exp ((M : ℝ) * Real.cos δ) / (δ * Real.exp ((M : ℝ) * Real.cos (δ / 2))) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (hDenLB M)
      _ = δ⁻¹ * (Real.exp ((M : ℝ) * Real.cos δ) / Real.exp ((M : ℝ) * Real.cos (δ / 2))) := by field_simp [ne_of_gt hδ0]
      _ = δ⁻¹ * (Real.exp (-(Real.cos (δ / 2) - Real.cos δ))) ^ M := by
          rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 2; ring
  exact squeeze_zero (fun M => div_nonneg (Real.exp_pos _).le (le_trans (by positivity) (hDenLB M))) hRatio
    (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).const_mul δ⁻¹)

/-- Uniform 1D Laplace concentration over a compact parameter space `X`. -/
lemma uniform_tendsto_expCosComb1 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (N : ℕ) [NeZero N] (F : X × U1 → ℝ) (hF : Continuous F) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ x : X,
      |(∫ θ : U1, F (x, θ) * expCosComb1 N M θ ∂u1HaarMeasure) /
          (∫ θ : U1, expCosComb1 N M θ ∂u1HaarMeasure) -
        (N : ℝ)⁻¹ * ∑ a : ZMod N, F (x, znToU1 N a)| < ε := by
  intro ε hε
  by_cases hXne : Nonempty X
  swap
  · exact ⟨0, fun _ _ x => absurd ⟨x⟩ hXne⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let B : ℝ := max B₀ 0
  have hB : ∀ p : X × U1, |F p| ≤ B := fun p =>
    le_trans (by simpa [Real.norm_eq_abs] using hB₀ p (Set.mem_univ p)) (le_max_left _ _)
  have hBnn : 0 ≤ B := le_max_right _ _
  have hUnif : ∃ δ > 0, δ < Real.pi ∧ ∀ (x : X) (a : ZMod N) (u : ℝ), |u| ≤ δ →
      |F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)| ≤ ε / 2 := by
    have hPerA : ∀ a : ZMod N, ∃ δ > 0, ∀ (x : X) (u : ℝ), |u| ≤ δ →
        |F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)| ≤ ε / 2 := fun a => by
      let H : X × ℝ → ℝ := fun p =>
        |F (p.1, ((znAngle N a + p.2 / (N : ℝ) : ℝ) : U1)) - F (p.1, znToU1 N a)|
      have hHCont : Continuous H :=
        ((hF.comp (continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
          (continuous_const.add (continuous_snd.div_const _))))).sub
          (hF.comp (continuous_fst.prodMk continuous_const))).abs
      obtain ⟨U, V, _, hVo, hXU, h0V, hUV⟩ :=
        generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (0 : ℝ)))
          (isOpen_lt hHCont continuous_const)
          (fun p hp => by
            have hp2 : p.2 = 0 := Set.mem_singleton_iff.mp hp.2
            show H p < ε / 2; simp [H, hp2, znToU1]; linarith)
      rcases Metric.isOpen_iff.mp hVo 0 (h0V rfl) with ⟨r, hr0, hrSub⟩
      refine ⟨r / 2, by linarith, fun x u hu => ?_⟩
      have huV : u ∈ V := hrSub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
      exact (show H (x, u) < ε / 2 from hUV ⟨hXU (Set.mem_univ x), huV⟩).le
    choose δa hδaPos hδaBound using hPerA
    let δ := min (Real.pi / 2) ((Finset.univ : Finset (ZMod N)).inf' Finset.univ_nonempty δa)
    refine ⟨δ, lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun a _ => hδaPos a),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]), fun x a u hu =>
        hδaBound a x u (hu.trans ((min_le_right _ _).trans (Finset.inf'_le δa (Finset.mem_univ a))))⟩
  obtain ⟨δ, hδ0, hδpi, hδBound⟩ := hUnif
  rcases (Metric.tendsto_atTop.mp (tendsto_laplace_cos_tail hδ0 hδpi))
    (ε / (2 * (4 * Real.pi * (B + 1)))) (by positivity) with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun M hM x => ?_⟩
  have hZpos : 0 < ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := by
    have h1 := integral_expCosComb1_pos N M
    rw [integral_expCosComb1_eq_single] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  rw [expCosComb1_integral_split N M (fun θ => F (x, θ))
    (hF.comp (continuous_const.prodMk continuous_id)), integral_expCosComb1_eq_single]
  have hRew : ((N : ℝ)⁻¹ * ∑ a : ZMod N, (2 * Real.pi)⁻¹ *
      ∫ u in (-Real.pi)..Real.pi,
        F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) * Real.exp ((M : ℝ) * Real.cos u)) /
      ((2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u)) -
      (N : ℝ)⁻¹ * ∑ a : ZMod N, F (x, znToU1 N a) =
      (N : ℝ)⁻¹ * ∑ a : ZMod N,
        (∫ u in (-Real.pi)..Real.pi,
          (F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)) *
            Real.exp ((M : ℝ) * Real.cos u)) /
          (∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u)) := by
    have hPiNe : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt h2pi)
    rw [mul_div_assoc, ← mul_sub, Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    have hCont1 : Continuous (fun u : ℝ =>
        F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) * Real.exp ((M : ℝ) * Real.cos u)) :=
      (hF.comp (continuous_const.prodMk (QuotientAddGroup.continuous_mk.comp
        (continuous_const.add (continuous_id.div_const _))))).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
    have hCont2 : Continuous (fun u : ℝ => F (x, znToU1 N a) * Real.exp ((M : ℝ) * Real.cos u)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
    have hSubInt : ∫ u in (-Real.pi)..Real.pi,
        (F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)) *
          Real.exp ((M : ℝ) * Real.cos u) =
        (∫ u in (-Real.pi)..Real.pi,
          F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) * Real.exp ((M : ℝ) * Real.cos u)) -
        F (x, znToU1 N a) * ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (hCont1.intervalIntegrable _ _) (hCont2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    rw [hSubInt, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hZpos), mul_div_mul_left _ _ hPiNe]
  rw [hRew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hEachA : ∀ a : ZMod N,
      |(∫ u in (-Real.pi)..Real.pi,
          (F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)) *
            Real.exp ((M : ℝ) * Real.cos u)) /
        (∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u))| < ε := fun a => by
    rw [abs_div, abs_of_pos hZpos, div_lt_iff₀ hZpos]
    let d : ℝ → ℝ := fun u => F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)) - F (x, znToU1 N a)
    have hdCont : Continuous d :=
      (hF.comp (continuous_const.prodMk (QuotientAddGroup.continuous_mk.comp
        (continuous_const.add (continuous_id.div_const _))))).sub continuous_const
    have hExpCont : Continuous (fun u : ℝ => Real.exp ((M : ℝ) * Real.cos u)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    have hPt : ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
        |d u * Real.exp ((M : ℝ) * Real.cos u)| ≤
          (ε / 2) * Real.exp ((M : ℝ) * Real.cos u) +
            (2 * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ) := fun u hu => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hIn : |u| ≤ δ
      · have h1 := hδBound x a u hIn
        have h2 : 0 ≤ (2 * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ) := by positivity
        nlinarith [Real.exp_pos ((M : ℝ) * Real.cos u)]
      · push Not at hIn
        have hdB : |d u| ≤ 2 * (B + 1) := by
          linarith [hB (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1)), hB (x, znToU1 N a),
            abs_sub (F (x, ((znAngle N a + u / (N : ℝ) : ℝ) : U1))) (F (x, znToU1 N a))]
        have hCosLe : Real.cos u ≤ Real.cos δ := by
          rw [← Real.cos_abs u]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδpi.le⟩
            ⟨abs_nonneg u, abs_le.mpr ⟨hu.1, hu.2⟩⟩ hIn.le
        have hExpLe : Real.exp ((M : ℝ) * Real.cos u) ≤ Real.exp ((M : ℝ) * Real.cos δ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCosLe (Nat.cast_nonneg M))
        have h3 : 0 ≤ (ε / 2) * Real.exp ((M : ℝ) * Real.cos u) := by positivity
        nlinarith [Real.exp_pos ((M : ℝ) * Real.cos u)]
    have hNormLe : |∫ u in (-Real.pi)..Real.pi, d u * Real.exp ((M : ℝ) * Real.cos u)| ≤
        ∫ u in (-Real.pi)..Real.pi,
          ((ε / 2) * Real.exp ((M : ℝ) * Real.cos u) +
            (2 * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ)) :=
      (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans
        (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hdCont.mul hExpCont).abs.intervalIntegrable _ _)
          (((continuous_const.mul hExpCont).add continuous_const).intervalIntegrable _ _) hPt)
    have hRhs : ∫ u in (-Real.pi)..Real.pi,
          ((ε / 2) * Real.exp ((M : ℝ) * Real.cos u) +
            (2 * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ)) =
        (ε / 2) * (∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u)) +
          (4 * Real.pi * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ) := by
      have hAdd := intervalIntegral.integral_add
        (f := fun u => (ε / 2) * Real.exp ((M : ℝ) * Real.cos u))
        (g := fun _ => (2 * (B + 1)) * Real.exp ((M : ℝ) * Real.cos δ))
        ((continuous_const.mul hExpCont).intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
        (continuous_const.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      rw [hAdd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hMbound := hM₀ M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZpos.le),
      div_lt_iff₀ hZpos] at hMbound
    have hpos : 0 < 4 * Real.pi * (B + 1) := by positivity
    have hMul := mul_lt_mul_of_pos_left hMbound hpos
    have hEq : 4 * Real.pi * (B + 1) * (ε / (2 * (4 * Real.pi * (B + 1))) *
        ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u)) =
        (ε / 2) * ∫ u in (-Real.pi)..Real.pi, Real.exp ((M : ℝ) * Real.cos u) := by field_simp [ne_of_gt hpos]
    linarith
  calc (N : ℝ)⁻¹ * |∑ a : ZMod N, _|
      ≤ (N : ℝ)⁻¹ * ∑ a : ZMod N, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ < (N : ℝ)⁻¹ * ∑ _a : ZMod N, ε := mul_lt_mul_of_pos_left
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hEachA a) (inv_pos.mpr hNpos)
    _ = ε := by simp [ZMod.card, inv_mul_cancel_left₀ (ne_of_gt hNpos)]

/-- Uniform Laplace concentration on `U1Torus (Fin n)` by induction on `n`. -/
lemma uniform_tendsto_expCosComb_fin :
    ∀ (n : ℕ) {X : Type*} [TopologicalSpace X] [CompactSpace X] (N : ℕ) [NeZero N]
      (F : X × U1Torus (Fin n) → ℝ), Continuous F →
      ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ x : X,
        |(∫ θ : U1Torus (Fin n), F (x, θ) * (∏ i : Fin n, expCosComb1 N M (θ i)) ∂(μU1Torus (Fin n))) /
            (∫ θ : U1Torus (Fin n), (∏ i : Fin n, expCosComb1 N M (θ i)) ∂(μU1Torus (Fin n))) -
          ((N : ℝ)⁻¹) ^ n * ∑ a : Fin n → ZMod N, F (x, fun i => znToU1 N (a i))| < ε
  | 0, X, _, _, N, _, F, _, ε, hε => ⟨0, fun M _ x => by
      have hEq : (fun θ : U1Torus (Fin 0) => F (x, θ)) = fun _ => F (x, Fin.elim0) :=
        funext fun θ => congrArg F (Prod.ext rfl (funext fun i => Fin.elim0 i))
      have hSum : ∑ a : Fin 0 → ZMod N, F (x, fun i => znToU1 N (a i)) = F (x, Fin.elim0) := by
        rw [Fintype.sum_unique]; exact congrArg F (Prod.ext rfl (funext fun i => Fin.elim0 i))
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul,
        hEq, hSum, integral_const, probReal_univ, one_smul, div_one, sub_self, abs_zero]
      exact hε⟩
  | n + 1, X, _, _, N, _, F, hF, ε, hε => by
      let eSplit : U1Torus (Fin (n + 1)) ≃ᵐ U1 × U1Torus (Fin n) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => U1) 0
      have hMP : MeasurePreserving eSplit (μU1Torus (Fin (n + 1))) (u1HaarMeasure.prod (μU1Torus (Fin n))) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => u1HaarMeasure) 0
      have hSymmCont : Continuous (fun q : U1 × U1Torus (Fin n) => eSplit.symm q) :=
        continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp continuous_snd) i
      let F' : (X × U1) × U1Torus (Fin n) → ℝ := fun p => F (p.1.1, eSplit.symm (p.1.2, p.2))
      have hF' : Continuous F' :=
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          (hSymmCont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      obtain ⟨M₁, hM₁⟩ := uniform_tendsto_expCosComb_fin n N F' hF' (ε / 2) (by linarith)
      let G : X × U1 → ℝ := fun p =>
        ((N : ℝ)⁻¹) ^ n * ∑ a : Fin n → ZMod N, F' (p, fun j => znToU1 N (a j))
      have hG : Continuous G := continuous_const.mul
        (continuous_finsetSum _ fun _ _ => hF'.comp (continuous_id.prodMk continuous_const))
      obtain ⟨M₂, hM₂⟩ := uniform_tendsto_expCosComb1 N G hG (ε / 2) (by linarith)
      refine ⟨max M₁ M₂, fun M hM x => ?_⟩
      let Z1 := ∫ θ₀ : U1, expCosComb1 N M θ₀ ∂u1HaarMeasure
      let Zn := ∫ θ' : U1Torus (Fin n), (∏ j : Fin n, expCosComb1 N M (θ' j)) ∂(μU1Torus (Fin n))
      have hZ1_pos : 0 < Z1 := integral_expCosComb1_pos N M
      have hZn_pos : 0 < Zn := by
        have hC : Continuous (fun θ' : U1Torus (Fin n) => ∏ j : Fin n, expCosComb1 N M (θ' j)) :=
          continuous_finsetProd _ fun j _ => (continuous_expCosComb1 N M).comp (continuous_apply j)
        obtain ⟨θ₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hC.continuousOn
        have hLe : (∏ j : Fin n, expCosComb1 N M (θ₀ j)) ≤ Zn :=
          (by simp : (∏ j : Fin n, expCosComb1 N M (θ₀ j)) =
            ∫ _θ' : U1Torus (Fin n), (∏ j : Fin n, expCosComb1 N M (θ₀ j)) ∂(μU1Torus (Fin n))) ▸
          integral_mono (integrable_const _)
            (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun θ' => hMin (Set.mem_univ θ')
        exact lt_of_lt_of_le (Finset.prod_pos fun _ _ => expCosComb1_pos N M _) hLe
      have hProdSplit : ∀ q : U1 × U1Torus (Fin n),
          (∏ i : Fin (n + 1), expCosComb1 N M ((eSplit.symm q) i)) =
            expCosComb1 N M q.1 * ∏ j : Fin n, expCosComb1 N M (q.2 j) := fun q => by
        rw [Fin.prod_univ_succ]; rfl
      let GM : U1 → ℝ := fun θ₀ =>
        (∫ θ' : U1Torus (Fin n), F' ((x, θ₀), θ') * (∏ j : Fin n, expCosComb1 N M (θ' j))
          ∂(μU1Torus (Fin n))) / Zn
      have hGM_cont : Continuous GM :=
        (continuous_integral_compact (μU1Torus (Fin n))
          (fun θ₀ θ' => F' ((x, θ₀), θ') * (∏ j : Fin n, expCosComb1 N M (θ' j)))
          ((hF'.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).mul
            (continuous_finsetProd _ fun j _ =>
              (continuous_expCosComb1 N M).comp ((continuous_apply j).comp continuous_snd)))).div_const Zn
      have hNumEq : (∫ θ : U1Torus (Fin (n + 1)),
          F (x, θ) * (∏ i : Fin (n + 1), expCosComb1 N M (θ i)) ∂(μU1Torus (Fin (n + 1)))) =
          (∫ θ₀ : U1, GM θ₀ * expCosComb1 N M θ₀ ∂u1HaarMeasure) * Zn := by
        rw [← hMP.symm.integral_comp']
        have hCongr : (∫ q : U1 × U1Torus (Fin n),
            F (x, eSplit.symm q) * (∏ i : Fin (n + 1), expCosComb1 N M ((eSplit.symm q) i))
            ∂(u1HaarMeasure.prod (μU1Torus (Fin n)))) =
            ∫ q : U1 × U1Torus (Fin n),
            F' ((x, q.1), q.2) * (expCosComb1 N M q.1 * ∏ j : Fin n, expCosComb1 N M (q.2 j))
            ∂(u1HaarMeasure.prod (μU1Torus (Fin n))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun q => by dsimp only; rw [hProdSplit])
        have hInt : Integrable (fun q : U1 × U1Torus (Fin n) =>
            F' ((x, q.1), q.2) * (expCosComb1 N M q.1 * ∏ j : Fin n, expCosComb1 N M (q.2 j)))
            (u1HaarMeasure.prod (μU1Torus (Fin n))) :=
          ((hF'.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).mul
            (((continuous_expCosComb1 N M).comp continuous_fst).mul
              (continuous_finsetProd _ fun j _ =>
                (continuous_expCosComb1 N M).comp ((continuous_apply j).comp continuous_snd)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [hCongr, MeasureTheory.integral_prod _ hInt, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ₀ => ?_)
        have hPull : ∫ θ' : U1Torus (Fin n), F' ((x, θ₀), θ') *
            (expCosComb1 N M θ₀ * ∏ j : Fin n, expCosComb1 N M (θ' j)) ∂(μU1Torus (Fin n)) =
            (∫ θ' : U1Torus (Fin n), F' ((x, θ₀), θ') *
              (∏ j : Fin n, expCosComb1 N M (θ' j)) ∂(μU1Torus (Fin n))) * expCosComb1 N M θ₀ := by
          rw [← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun θ' => by ring)
        dsimp only; rw [hPull]; dsimp only [GM]; field_simp [ne_of_gt hZn_pos]
      have hDenEq : (∫ θ : U1Torus (Fin (n + 1)),
          (∏ i : Fin (n + 1), expCosComb1 N M (θ i)) ∂(μU1Torus (Fin (n + 1)))) = Z1 * Zn := by
        rw [← hMP.symm.integral_comp']
        have hCongr : (∫ q : U1 × U1Torus (Fin n),
            (∏ i : Fin (n + 1), expCosComb1 N M ((eSplit.symm q) i))
            ∂(u1HaarMeasure.prod (μU1Torus (Fin n)))) =
            ∫ q : U1 × U1Torus (Fin n), expCosComb1 N M q.1 * (∏ j : Fin n, expCosComb1 N M (q.2 j))
            ∂(u1HaarMeasure.prod (μU1Torus (Fin n))) :=
          integral_congr_ae (Filter.Eventually.of_forall hProdSplit)
        rw [hCongr]
        exact (MeasureTheory.integral_prod_mul (μ := u1HaarMeasure) (ν := μU1Torus (Fin n))
          (f := fun θ₀ : U1 => expCosComb1 N M θ₀)
          (g := fun θ' : U1Torus (Fin n) => ∏ j : Fin n, expCosComb1 N M (θ' j)))
      have hSumEq : ((N : ℝ)⁻¹) ^ (n + 1) *
            ∑ a : Fin (n + 1) → ZMod N, F (x, fun i => znToU1 N (a i)) =
          (N : ℝ)⁻¹ * ∑ a₀ : ZMod N, G (x, znToU1 N a₀) := by
        rw [pow_succ', mul_assoc]; congr 1
        have hBi : ∑ a : Fin (n + 1) → ZMod N, F (x, fun i => znToU1 N (a i)) =
            ∑ p : ZMod N × (Fin n → ZMod N), F' ((x, znToU1 N p.1), fun j => znToU1 N (p.2 j)) := by
          refine (Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ h => Prod.ext (by simpa using congrFun h 0)
              (funext fun j => by simpa using congrFun h j.succ))
            (fun a _ => ⟨(a 0, fun j => a j.succ), Finset.mem_univ _,
              funext fun i => by cases i using Fin.cases <;> simp⟩)
            (fun p _ => by
              dsimp only [F']
              refine congrArg F (Prod.ext rfl (funext fun i => ?_))
              cases i using Fin.cases with
              | zero => simp [eSplit]
              | succ j => simp [eSplit])).symm
        rw [hBi, Fintype.sum_prod_type, Finset.mul_sum]
      rw [hNumEq, hDenEq, mul_div_mul_right _ _ (ne_of_gt hZn_pos), hSumEq]
      have hDiff1 : |(∫ θ₀, GM θ₀ * expCosComb1 N M θ₀ ∂u1HaarMeasure) / Z1 -
          (∫ θ₀, G (x, θ₀) * expCosComb1 N M θ₀ ∂u1HaarMeasure) / Z1| ≤ ε / 2 := by
        rw [← sub_div, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
        have hI1 : Integrable (fun θ₀ => GM θ₀ * expCosComb1 N M θ₀) u1HaarMeasure :=
          (hGM_cont.mul (continuous_expCosComb1 N M)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hI2 : Integrable (fun θ₀ => G (x, θ₀) * expCosComb1 N M θ₀) u1HaarMeasure :=
          ((hG.comp (continuous_const.prodMk continuous_id)).mul (continuous_expCosComb1 N M)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hI1 hI2]
        calc |∫ θ₀, (GM θ₀ * expCosComb1 N M θ₀ - G (x, θ₀) * expCosComb1 N M θ₀) ∂u1HaarMeasure|
            = ‖∫ θ₀, (GM θ₀ - G (x, θ₀)) * expCosComb1 N M θ₀ ∂u1HaarMeasure‖ := by
              rw [Real.norm_eq_abs]; congr 1
              exact integral_congr_ae (Filter.Eventually.of_forall fun θ₀ => by ring)
          _ ≤ ∫ θ₀, ‖(GM θ₀ - G (x, θ₀)) * expCosComb1 N M θ₀‖ ∂u1HaarMeasure :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ θ₀, (ε / 2) * expCosComb1 N M θ₀ ∂u1HaarMeasure := by
              refine integral_mono
                (((hGM_cont.sub (hG.comp (continuous_const.prodMk continuous_id))).mul
                  (continuous_expCosComb1 N M)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).norm
                ((continuous_const.mul (continuous_expCosComb1 N M)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) fun θ₀ => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expCosComb1_pos N M θ₀)]
              exact mul_le_mul_of_nonneg_right
                (hM₁ M (le_trans (le_max_left _ _) hM) (x, θ₀)).le (expCosComb1_pos N M θ₀).le
          _ = (ε / 2) * Z1 := integral_const_mul _ _
      have hDiff2 := hM₂ M (le_trans (le_max_right _ _) hM) x
      linarith [abs_sub_le
        ((∫ θ₀, GM θ₀ * expCosComb1 N M θ₀ ∂u1HaarMeasure) / Z1)
        ((∫ θ₀, G (x, θ₀) * expCosComb1 N M θ₀ ∂u1HaarMeasure) / Z1)
        ((N : ℝ)⁻¹ * ∑ a₀ : ZMod N, G (x, znToU1 N a₀))]

/-- Multi-dimensional `ℤ_N` Dirac-comb concentration theorem on `U1Torus ι`. -/
theorem tendsto_expCosComb_u1Torus {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun M : ℕ =>
      (∫ θ : U1Torus ι, F θ * (∏ i : ι, expCosComb1 N M (θ i)) ∂(μU1Torus ι)) /
        (∫ θ : U1Torus ι, (∏ i : ι, expCosComb1 N M (θ i)) ∂(μU1Torus ι)))
      atTop (nhds (((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eM : U1Torus (Fin (Fintype.card ι)) ≃ᵐ U1Torus ι := MeasurableEquiv.piCongrLeft (fun _ => U1) e
  have hContEM : Continuous eM := (Homeomorph.piCongrLeft (Y := fun _ => U1) e).continuous
  have hMP : MeasurePreserving eM (μU1Torus (Fin (Fintype.card ι))) (μU1Torus ι) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) e
  have hEM_apply : ∀ (θ : U1Torus (Fin (Fintype.card ι))) (i : Fin (Fintype.card ι)),
      eM θ (e i) = θ i := fun θ i => Equiv.piCongrLeft_apply_apply (fun _ => U1) e θ i
  have hNum : ∀ M : ℕ, (∫ θ : U1Torus ι, F θ * (∏ i : ι, expCosComb1 N M (θ i)) ∂(μU1Torus ι)) =
      ∫ θ : U1Torus (Fin (Fintype.card ι)),
        F (eM θ) * (∏ i : Fin (Fintype.card ι), expCosComb1 N M (θ i)) ∂(μU1Torus (Fin (Fintype.card ι))) := fun M => by
    rw [← hMP.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only; congr 1; rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => congrArg (expCosComb1 N M) (hEM_apply θ i)
  have hDen : ∀ M : ℕ, (∫ θ : U1Torus ι, (∏ i : ι, expCosComb1 N M (θ i)) ∂(μU1Torus ι)) =
      ∫ θ : U1Torus (Fin (Fintype.card ι)),
        (∏ i : Fin (Fintype.card ι), expCosComb1 N M (θ i)) ∂(μU1Torus (Fin (Fintype.card ι))) := fun M => by
    rw [← hMP.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only; rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => congrArg (expCosComb1 N M) (hEM_apply θ i)
  have hSum : ∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) =
      ∑ a : Fin (Fintype.card ι) → ZMod N, F (eM (fun i => znToU1 N (a i))) := by
    rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ => ZMod N) e)]
    refine Finset.sum_congr rfl fun a _ => congrArg F (funext fun j => ?_)
    change znToU1 N ((Equiv.piCongrLeft (fun _ => ZMod N) e a) j) =
      (Equiv.piCongrLeft (fun _ => U1) e (fun i => znToU1 N (a i))) j
    simp [Equiv.piCongrLeft_apply]
  simp_rw [hNum, hDen, hSum]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := uniform_tendsto_expCosComb_fin (Fintype.card ι) (X := Unit) N
    (fun p => F (eM p.2)) ((hF.comp hContEM).comp continuous_snd) ε hε
  exact ⟨M₀, fun M hM => by simpa [Real.dist_eq] using hM₀ M hM ()⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
