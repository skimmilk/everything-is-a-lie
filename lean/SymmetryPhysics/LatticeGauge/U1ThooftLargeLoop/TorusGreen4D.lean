/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.TorusHeatBounds1D

/-!
# Uniform 4D Torus Discrete Green's Function Pointwise `1 / (‖x‖_∞² + 1)` Decay

Defines the 4D periodic torus discrete Green's function `torusGreen4D M x` on `T⁴(M)` (`M ≥ 2`)
and proves its box-size-uniform pointwise decay via the 1D heat-kernel factorization:

1. `prod_torusHeat1D_sub_inv`: exact Fourier identity
   `∏_{ν : Fin 4} torusHeat1D M t (x ν) - 1 / M⁴ = (1 / M⁴) ∑_{p ≠ 0} e^{-t lapEig M p} cos(2π p·x / M)`.
2. `torusGreen4D_eq_heat_integral`: exact splitting at `t = M²` into `(0, M²]` and `(M², ∞)`.
3. **`abs_torusGreen4D_le`:** for EVERY `M ≥ 2` and EVERY `x : Vertex (isoL M)`:
   `|torusGreen4D M x| ≤ 1806 / ((torusLinfDist M x : ℝ) ^ 2 + 1)`.
-/

open scoped Real BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-- `ℓ^∞` distance on the 4D periodic torus `T⁴(M)`. -/
def torusLinfDist (M : ℕ) [NeZero M] (x : Vertex (isoL M)) : ℕ :=
  Finset.univ.sup fun ν : Fin 4 => torusDist1D M (x ν)

lemma torusDist1D_le_torusLinfDist (M : ℕ) [NeZero M] (x : Vertex (isoL M)) (ν : Fin 4) :
    torusDist1D M (x ν) ≤ torusLinfDist M x :=
  Finset.le_sup (f := fun ν' : Fin 4 => torusDist1D M (x ν')) (Finset.mem_univ ν)

lemma torusLinfDist_le_half (M : ℕ) [NeZero M] (x : Vertex (isoL M)) :
    2 * torusLinfDist M x ≤ M := by
  have hNe : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ν, _, hν⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) hNe
    (fun ν' : Fin 4 => torusDist1D M (x ν'))
  rw [torusLinfDist, hν]; exact torusDist1D_le_half M (x ν)

/-- 4D periodic torus scalar discrete Green's function on `T⁴(M)`:
`G_M(x) = (1 / M⁴) ∑_{p ∈ T⁴(M) \ {0}} (1 / lapEig M p) * cos(2π (p · x) / M)`. -/
def torusGreen4D (M : ℕ) [NeZero M] (x : Vertex (isoL M)) : ℝ :=
  (1 / (M : ℝ) ^ 4) *
    ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
      (1 / lapEig M p) * Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ))

/-- Exact 4D heat-kernel product identity on `T⁴(M)`. -/
lemma prod_torusHeat1D_sub_inv (M : ℕ) [NeZero M] (t : ℝ) (x : Vertex (isoL M)) :
    (∏ ν : Fin 4, torusHeat1D M t (x ν)) - 1 / (M : ℝ) ^ 4 =
      (1 / (M : ℝ) ^ 4) *
        ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
          Real.exp (-t * lapEig M p) *
            Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)) := by
  have hProdC : ((∏ ν : Fin 4, torusHeat1D M t (x ν) : ℝ) : ℂ) =
      (1 / (M : ℂ) ^ 4) * ∑ p : Vertex (isoL M),
        (Real.exp (-t * lapEig M p) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℂ) / (M : ℂ)) := by
    rw [Complex.ofReal_prod]
    simp_rw [(torusHeat1D_eq_cexp M t _).1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_div_pow]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum]
    congr 1
    · congr 2; unfold lapEig; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    · rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2; push_cast; rfl
  have hRe := congrArg Complex.re hProdC
  rw [Complex.ofReal_re] at hRe
  have hReRHS : ((1 / (M : ℂ) ^ 4) * ∑ p : Vertex (isoL M),
      (Real.exp (-t * lapEig M p) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℂ) / (M : ℂ))).re =
      (1 / (M : ℝ) ^ 4) * ∑ p : Vertex (isoL M),
        Real.exp (-t * lapEig M p) *
          Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)) := by
    have hPre : (1 / (M : ℂ) ^ 4) = ((1 / (M : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hPre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show 2 * (Real.pi : ℂ) * Complex.I * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℂ) / (M : ℂ) =
        ((2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [hReRHS] at hRe
  rw [hRe, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex (isoL M)))]
  have hLap0 : lapEig M 0 = 0 := by unfold lapEig; simp
  simp only [hLap0, mul_zero, Real.exp_zero, Pi.zero_apply, ZMod.val_zero, zero_mul,
    Finset.sum_const_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one, mul_add]
  ring

private lemma integral_exp_neg_mul_Ioc {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    (∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-a * t)) = (1 - Real.exp (-a * T)) / a := by
  rw [← intervalIntegral.integral_of_le hT]
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    exact ((h1.exp.neg).div_const a).congr_deriv (by field_simp [ha.ne'])
  have hInt : IntervalIntegrable (fun x : ℝ => Real.exp (-a * x)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Splitting `torusGreen4D M x` at cutoff time `T = M²`. -/
lemma torusGreen4D_split (M : ℕ) [NeZero M] (x : Vertex (isoL M)) :
    torusGreen4D M x =
      (∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2),
        ((∏ ν : Fin 4, torusHeat1D M t (x ν)) - 1 / (M : ℝ) ^ 4)) +
      (1 / (M : ℝ) ^ 4) *
        ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
          (Real.exp (-((M : ℝ) ^ 2) * lapEig M p) / lapEig M p) *
            Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)) := by
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
  simp_rw [prod_torusHeat1D_sub_inv M _ x]
  have hIntP : ∀ p : Vertex (isoL M), IntegrableOn
      (fun t : ℝ => Real.exp (-t * lapEig M p) *
        Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)))
      (Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2)) := fun p =>
    (((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul continuous_const).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  rw [integral_const_mul, integral_finsetSum _ fun p _ => hIntP p]
  have hEach : ∀ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
      (∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2),
        Real.exp (-t * lapEig M p) *
          Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ))) =
      ((1 - Real.exp (-((M : ℝ) ^ 2) * lapEig M p)) / lapEig M p) *
        Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)) := fun p hp => by
    rw [integral_mul_const]
    congr 1
    have hEq : (fun t : ℝ => Real.exp (-t * lapEig M p)) = fun t : ℝ => Real.exp (-(lapEig M p) * t) :=
      funext fun t => by congr 1; ring
    rw [hEq, integral_exp_neg_mul_Ioc (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)) hM2]
    congr 2; congr 1; ring
  rw [Finset.sum_congr rfl hEach, ← mul_add, ← Finset.sum_add_distrib]
  unfold torusGreen4D; congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlp := (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).ne'
  field_simp [hlp]; ring

private lemma lapEig_ge_sixteen_div_sq (M : ℕ) [NeZero M] {p : Vertex (isoL M)} (hp : p ≠ 0) :
    16 / (M : ℝ) ^ 2 ≤ lapEig M p := by
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, p ν ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have hMP : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hd1 : 1 ≤ torusDist1D M (p ν) := by
    have hvPos : 0 < (p ν).val := Nat.pos_of_ne_zero fun h => hν ((ZMod.val_eq_zero _).mp h)
    have hvLt : (p ν).val < M := (p ν).val_lt
    unfold torusDist1D; omega
  have hEqSin : Real.sin (Real.pi * ((p ν).val : ℝ) / (M : ℝ)) =
      Real.sin (Real.pi * (torusDist1D M (p ν) : ℝ) / (M : ℝ)) := by
    unfold torusDist1D; by_cases h : (p ν).val ≤ M - (p ν).val
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), ← Real.sin_pi_sub]; congr 1
      rw [Nat.cast_sub (p ν).val_lt.le]; field_simp [hMP.ne']
  have hdLe : (torusDist1D M (p ν) : ℝ) ≤ (M : ℝ) / 2 := by
    have h2 : 2 * (torusDist1D M (p ν) : ℝ) ≤ (M : ℝ) := by exact_mod_cast torusDist1D_le_half M (p ν)
    linarith
  have hJ := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (torusDist1D M (p ν) : ℝ) / (M : ℝ))
    (by rw [div_le_div_iff₀ hMP (by norm_num)]; nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * (torusDist1D M (p ν) : ℝ) / (M : ℝ)) =
    2 * (torusDist1D M (p ν) : ℝ) / (M : ℝ) by field_simp [Real.pi_ne_zero, hMP.ne']] at hJ
  have hd1R : (1 : ℝ) ≤ (torusDist1D M (p ν) : ℝ) := by exact_mod_cast hd1
  have hSinGe : 2 / (M : ℝ) ≤ Real.sin (Real.pi * ((p ν).val : ℝ) / (M : ℝ)) := by
    rw [hEqSin]
    exact (div_le_div_of_nonneg_right (by linarith) hMP.le).trans hJ
  have hSq : 4 / (M : ℝ) ^ 2 ≤ (Real.sin (Real.pi * ((p ν).val : ℝ) / (M : ℝ))) ^ 2 := by
    calc 4 / (M : ℝ) ^ 2 = (2 / (M : ℝ)) ^ 2 := by ring
      _ ≤ _ := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 / (M : ℝ) by positivity]) hSinGe
  have hSingle : 4 * (Real.sin (Real.pi * ((p ν).val : ℝ) / (M : ℝ))) ^ 2 ≤ lapEig M p :=
    Finset.single_le_sum (f := fun ρ : Fin 4 => 4 * (Real.sin (Real.pi * ((p ρ).val : ℝ) / (M : ℝ))) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ ν)
  linarith [show 4 * (4 / (M : ℝ) ^ 2) = 16 / (M : ℝ) ^ 2 by ring]

/-- **Uniform 4D Torus Discrete Green's Function Decay (`M ≥ 2`):**
For EVERY `M ≥ 2` and EVERY `x : Vertex (isoL M)`:
`|torusGreen4D M x| ≤ 1806 / ((torusLinfDist M x : ℝ) ^ 2 + 1)`. -/
theorem abs_torusGreen4D_le (M : ℕ) [NeZero M] (hM : 2 ≤ M) (x : Vertex (isoL M)) :
    |torusGreen4D M x| ≤ 1806 / ((torusLinfDist M x : ℝ) ^ 2 + 1) := by
  have hMP : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  by_cases hd0 : torusLinfDist M x = 0
  · rw [hd0, Nat.cast_zero, zero_pow (by decide), zero_add, div_one]
    have h4 : |torusGreen4D M x| ≤ 4 := by
      unfold torusGreen4D
      rw [abs_mul, abs_of_pos (by positivity)]
      calc (1 / (M : ℝ) ^ 4) * |∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, _|
          ≤ (1 / (M : ℝ) ^ 4) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
              |(1 / lapEig M p) * Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (M : ℝ) ^ 4) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, (1 / lapEig M p) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
            rw [abs_mul, abs_of_pos (one_div_pos.mpr (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)))]
            exact mul_le_of_le_one_right (one_div_pos.mpr (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp))).le
              (Real.abs_cos_le_one _)
        _ ≤ 4 := sum_inv_lapEig4_le M hM
    linarith
  · set d : ℕ := torusLinfDist M x with hdDef
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hdRPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdHalf : 2 * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast torusLinfDist_le_half M x
    have hNe4 : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨μ, _, hμEq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) hNe4
      (fun ν : Fin 4 => torusDist1D M (x ν))
    have hDistμ : torusDist1D M (x μ) = d := hμEq.symm
    have hd4LeSq : (d : ℝ) / 4 ≤ (d : ℝ) ^ 2 := by
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith
    have hdSqLeM2 : (d : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    -- Piece 1: tail beyond `M²` is `≤ 1 / M² ≤ 1 / (4 d²)`
    have hTail : |(1 / (M : ℝ) ^ 4) *
        ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
          (Real.exp (-((M : ℝ) ^ 2) * lapEig M p) / lapEig M p) *
            Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ))| ≤
        1 / (4 * (d : ℝ) ^ 2) := by
      have hSum1D : (∑ q : ZMod M, Real.exp (-4 * (M : ℝ) ^ 2 * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2)) ≤
          2 * (M : ℝ) := by
        have h0 := torusHeat1D_zero_le M (by positivity : 0 < (M : ℝ) ^ 2)
        rw [Real.sqrt_sq hMP.le] at h0
        unfold torusHeat1D at h0
        simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one] at h0
        rw [one_div_mul_eq_div, div_le_iff₀ hMP] at h0
        have hRhs : (1 / (M : ℝ) + 1 / (2 * (M : ℝ))) * (M : ℝ) = 3 / 2 := by field_simp [hMP.ne']; ring
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        linarith
      have hSum4D : (∑ p : Vertex (isoL M), Real.exp (-((M : ℝ) ^ 2) * lapEig M p)) ≤ 16 := by
        have h1 : (∑ q : ZMod M, Real.exp (-4 * (M : ℝ) ^ 2 * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2)) ≤ 2 := by
          have h0 := torusHeat1D_zero_le M (by positivity : 0 < (M : ℝ) ^ 2)
          rw [Real.sqrt_sq hMP.le] at h0
          unfold torusHeat1D at h0
          simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one] at h0
          rw [one_div_mul_eq_div, div_le_iff₀ hMP] at h0
          have hRhs : (1 / (M : ℝ) + 1 / (2 * (M : ℝ))) * (M : ℝ) = 3 / 2 := by field_simp [hMP.ne']; ring
          linarith
        have hProd : (∑ p : Vertex (isoL M), Real.exp (-((M : ℝ) ^ 2) * lapEig M p)) =
            (∑ q : ZMod M, Real.exp (-4 * (M : ℝ) ^ 2 * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2)) ^ 4 := by
          conv_rhs => rw [show (4 : ℕ) = (Finset.univ : Finset (Fin 4)).card by simp,
            ← Finset.prod_const, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Real.exp_sum]; congr 1; unfold lapEig; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
        rw [hProd]
        calc _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1 4
          _ = 16 := by norm_num
      have hBnd : |(1 / (M : ℝ) ^ 4) *
          ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
            (Real.exp (-((M : ℝ) ^ 2) * lapEig M p) / lapEig M p) *
              Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ))| ≤
          1 / (M : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc (1 / (M : ℝ) ^ 4) * |∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, _|
            ≤ (1 / (M : ℝ) ^ 4) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
                Real.exp (-((M : ℝ) ^ 2) * lapEig M p) * ((M : ℝ) ^ 2 / 16) := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun p hp => ?_)) (by positivity)
              have hlp := lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)
              rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hlp)]
              refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
              rw [div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hInv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 16 / (M : ℝ) ^ 2)
                (lapEig_ge_sixteen_div_sq M (Finset.ne_of_mem_erase hp))
              rwa [one_div, one_div_div] at hInv
          _ = ((1 / (M : ℝ) ^ 4) * ((M : ℝ) ^ 2 / 16)) *
                ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, Real.exp (-((M : ℝ) ^ 2) * lapEig M p) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ ((1 / (M : ℝ) ^ 4) * ((M : ℝ) ^ 2 / 16)) * 16 :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ => (Real.exp_pos _).le).trans hSum4D) (by positivity)
          _ = 1 / (M : ℝ) ^ 2 := by field_simp [hMP.ne']
      exact hBnd.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    -- Piece 2: integral on `(0, M²]` of `|H_t(x) - 1/M⁴| ≤ H_t(x) + 1/M⁴`
    let H (t : ℝ) : ℝ := ∏ ν : Fin 4, torusHeat1D M t (x ν)
    have hHCont : Continuous H :=
      continuous_finsetProd _ fun ν _ =>
        continuous_const.mul (continuous_finsetSum _ fun q _ =>
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
    have hHInt : ∀ a b : ℝ, IntegrableOn H (Set.Ioc a b) := fun a b =>
      (hHCont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    have hHnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ H t := fun t ht =>
      Finset.prod_nonneg fun ν _ => torusHeat1D_nonneg M ht (x ν)
    have hSubInt : |∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), (H t - 1 / (M : ℝ) ^ 4)| ≤
        (∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), H t) + 1 / (4 * (d : ℝ) ^ 2) := by
      have h1 : |∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), (H t - 1 / (M : ℝ) ^ 4)| ≤
          ∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), (H t + 1 / (M : ℝ) ^ 4) :=
        (abs_integral_le_integral_abs).trans (setIntegral_mono_on
          ((hHInt 0 ((M : ℝ) ^ 2)).sub (integrableOn_const (by simp))).abs
          ((hHInt 0 ((M : ℝ) ^ 2)).add (integrableOn_const (by simp))) measurableSet_Ioc fun t ht => by
            have h0 := hHnn t ht.1.le
            rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 4 by positivity])
      rw [integral_add (hHInt 0 ((M : ℝ) ^ 2)) (integrableOn_const (by simp)), setIntegral_const,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h1
      have hInvLe : (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 4) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
        rw [show (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 4) = 1 / (M : ℝ) ^ 2 by field_simp [hMP.ne']]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    -- Split `∫_0^{M²} H` into `(0, d/4]`, `(d/4, d²]`, `(d², M²]`
    have hSplit3 : (∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), H t) =
        (∫ t in Set.Ioc (0 : ℝ) ((d : ℝ) / 4), H t) +
        (∫ t in Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2), H t) +
        (∫ t in Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2), H t) := by
      have h12 : Set.Ioc (0 : ℝ) ((d : ℝ) ^ 2) = Set.Ioc (0 : ℝ) ((d : ℝ) / 4) ∪ Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by positivity) hd4LeSq).symm
      have h123 : Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2) = Set.Ioc (0 : ℝ) ((d : ℝ) ^ 2) ∪ Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by positivity) hdSqLeM2).symm
      rw [h123, setIntegral_union (Set.disjoint_left.mpr fun _ ha hb => by linarith [ha.2, hb.1])
          measurableSet_Ioc (hHInt _ _) (hHInt _ _),
        h12, setIntegral_union (Set.disjoint_left.mpr fun _ ha hb => by linarith [ha.2, hb.1])
          measurableSet_Ioc (hHInt _ _) (hHInt _ _)]
    -- Piece 2a: `∫_0^{d/4} H ≤ 384 / d²`
    have hP1 : (∫ t in Set.Ioc (0 : ℝ) ((d : ℝ) / 4), H t) ≤ 384 / (d : ℝ) ^ 2 := by
      have hPt : ∀ t ∈ Set.Ioc (0 : ℝ) ((d : ℝ) / 4), H t ≤ 4 * Real.exp (-((d : ℝ) / 4)) := fun t ht => by
        have hLeμ : H t ≤ torusHeat1D M t (x μ) := by
          dsimp only [H]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
          exact mul_le_of_le_one_right (torusHeat1D_nonneg M ht.1.le _)
            (Finset.prod_le_one (fun ν _ => torusHeat1D_nonneg M ht.1.le _)
              (fun ν _ => (torusHeat1D_le_zero M t _).trans (torusHeat1D_zero_le_one M ht.1.le)))
        have hOff := torusHeat1D_offdiag_le M ht.1.le (x μ) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
        rw [hDistμ] at hOff
        have hZ1 : torusHeat1D M (t / 2) 0 ≤ 1 := torusHeat1D_zero_le_one M (by linarith [ht.1])
        have hExpLe : Real.exp (-1 * ((d : ℝ) / 2) + t * 1 ^ 2) ≤ Real.exp (-((d : ℝ) / 4)) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        calc H t ≤ torusHeat1D M t (x μ) := hLeμ
          _ ≤ 4 * torusHeat1D M (t / 2) 0 * Real.exp (-1 * ((d : ℝ) / 2) + t * 1 ^ 2) := hOff
          _ ≤ 4 * 1 * Real.exp (-((d : ℝ) / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hZ1 (by norm_num)) hExpLe (Real.exp_pos _).le (by norm_num)
          _ = 4 * Real.exp (-((d : ℝ) / 4)) := by ring
      have hIntLe := setIntegral_mono_on (hHInt _ _) (integrableOn_const (by simp)) measurableSet_Ioc hPt
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul] at hIntLe
      have hExp3 : Real.exp (-((d : ℝ) / 4)) ≤ 384 / (d : ℝ) ^ 3 := by
        have hPow := Real.pow_div_factorial_le_exp ((d : ℝ) / 4) (by positivity) 3
        have hFac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
        rw [hFac] at hPow
        rw [Real.exp_neg]
        calc (Real.exp ((d : ℝ) / 4))⁻¹ ≤ (((d : ℝ) / 4) ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) hPow
          _ = 384 / (d : ℝ) ^ 3 := by ring
      calc (∫ t in Set.Ioc (0 : ℝ) ((d : ℝ) / 4), H t)
          ≤ (d : ℝ) / 4 * (4 * Real.exp (-((d : ℝ) / 4))) := hIntLe
        _ = (d : ℝ) * Real.exp (-((d : ℝ) / 4)) := by ring
        _ ≤ (d : ℝ) * (384 / (d : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hExp3 hdRPos.le
        _ = 384 / (d : ℝ) ^ 2 := by field_simp [hdRPos.ne']
    -- Piece 2b: `∫_{d/4}^{d²} H ≤ 512 / d²`
    have hP2 : (∫ t in Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2), H t) ≤ 512 / (d : ℝ) ^ 2 := by
      have hPt : ∀ t ∈ Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2),
          H t ≤ (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) := fun t ht => by
        have htPos : 0 < t := lt_trans (by positivity) ht.1
        have hInvM : 1 / (M : ℝ) ≤ 1 / Real.sqrt t :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr htPos) (Real.sqrt_le_iff.mpr ⟨hMP.le, le_trans ht.2 hdSqLeM2⟩)
        have hOther : ∀ ν : Fin 4, torusHeat1D M t (x ν) ≤ 3 / (2 * Real.sqrt t) := fun ν => by
          have h1 := (torusHeat1D_le_zero M t (x ν)).trans (torusHeat1D_zero_le M htPos)
          linarith [show 1 / Real.sqrt t + 1 / (2 * Real.sqrt t) = 3 / (2 * Real.sqrt t) by ring]
        have hHalf0 : torusHeat1D M (t / 2) 0 ≤ 2 / Real.sqrt t := by
          have h1 := torusHeat1D_zero_le M (by positivity : 0 < t / 2)
          have hSq2 : Real.sqrt t ≤ 2 * Real.sqrt (t / 2) := by
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [Real.sq_sqrt htPos.le, mul_pow, Real.sq_sqrt (by linarith)]; linarith
          have h2 : 1 / (2 * Real.sqrt (t / 2)) ≤ 1 / Real.sqrt t :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr htPos) hSq2
          linarith [show 1 / Real.sqrt t + 1 / Real.sqrt t = 2 / Real.sqrt t by ring]
        set lam : ℝ := (d : ℝ) / (4 * t)
        have hlam0 : 0 ≤ lam := by positivity
        have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one (by positivity)]; linarith [ht.1]
        have hOff := torusHeat1D_offdiag_le M htPos.le (x μ) hlam0 hlam1
        rw [hDistμ] at hOff
        have hExpEq : -lam * ((d : ℝ) / 2) + t * lam ^ 2 = -((d : ℝ) ^ 2 / (16 * t)) := by
          dsimp only [lam]; field_simp [htPos.ne']; ring
        rw [hExpEq] at hOff
        have hμBnd : torusHeat1D M t (x μ) ≤ (8 / Real.sqrt t) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) :=
          hOff.trans (mul_le_mul_of_nonneg_right
            (by linarith [show 4 * (2 / Real.sqrt t) = 8 / Real.sqrt t by ring]) (Real.exp_pos _).le)
        have hProd3 : (∏ ν ∈ (Finset.univ : Finset (Fin 4)).erase μ, torusHeat1D M t (x ν)) ≤
            4 / (Real.sqrt t) ^ 3 := by
          calc _ ≤ ∏ _ν ∈ (Finset.univ : Finset (Fin 4)).erase μ, (3 / (2 * Real.sqrt t)) :=
                Finset.prod_le_prod (fun ν _ => torusHeat1D_nonneg M htPos.le _) fun ν _ => hOther ν
            _ = (3 / (2 * Real.sqrt t)) ^ 3 := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
            _ = (27 / 8 : ℝ) / (Real.sqrt t) ^ 3 := by ring
            _ ≤ 4 / (Real.sqrt t) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        dsimp only [H]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
        have hProd4 := mul_le_mul hμBnd hProd3
          (Finset.prod_nonneg fun ν _ => torusHeat1D_nonneg M htPos.le _) (by positivity)
        have hSq4 : (Real.sqrt t) * (Real.sqrt t) ^ 3 = t ^ 2 := by
          have := Real.sq_sqrt htPos.le; nlinarith [pow_two (Real.sqrt t)]
        calc _ ≤ (8 / Real.sqrt t) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) * (4 / (Real.sqrt t) ^ 3) := hProd4
          _ = (32 / ((Real.sqrt t) * (Real.sqrt t) ^ 3)) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) := by ring
          _ = (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) := by rw [hSq4]
      let G (t : ℝ) : ℝ := (512 / (d : ℝ) ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t)))
      have hGDeriv : ∀ t ∈ Set.uIcc ((d : ℝ) / 4) ((d : ℝ) ^ 2),
          HasDerivAt G ((32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t)))) t := fun t ht => by
        rw [Set.uIcc_of_le hd4LeSq] at ht
        have htPos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        have hInv : HasDerivAt (fun x : ℝ => -((d : ℝ) ^ 2 / 16) * x⁻¹) ((d : ℝ) ^ 2 / (16 * t ^ 2)) t := by
          have := ((hasDerivAt_inv htPos.ne').const_mul (-((d : ℝ) ^ 2 / 16)))
          exact this.congr_deriv (by ring)
        have hE : HasDerivAt (fun x : ℝ => Real.exp (-((d : ℝ) ^ 2 / (16 * x))))
            (Real.exp (-((d : ℝ) ^ 2 / (16 * t))) * ((d : ℝ) ^ 2 / (16 * t ^ 2))) t := by
          have hE' := hInv.exp
          have hEqE : (fun x : ℝ => Real.exp (-((d : ℝ) ^ 2 / (16 * x)))) =
              fun x : ℝ => Real.exp (-((d : ℝ) ^ 2 / 16) * x⁻¹) :=
            funext fun x => by congr 1; ring
          rw [hEqE]
          exact hE'.congr_deriv (by congr 2; ring)
        exact (hE.const_mul (512 / (d : ℝ) ^ 2)).congr_deriv (by field_simp [hdRPos.ne', htPos.ne']; ring)
      have hContR : ContinuousOn (fun t : ℝ => (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))))
          (Set.Icc ((d : ℝ) / 4) ((d : ℝ) ^ 2)) := by
        refine (continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
          pow_ne_zero 2 (lt_of_lt_of_le (by positivity) ht.1).ne').mul ?_
        exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.div
          (continuousOn_const.mul continuousOn_id) fun t ht =>
            mul_ne_zero (by norm_num) (lt_of_lt_of_le (by positivity) ht.1).ne').neg)
      have hIntR : IntegrableOn (fun t : ℝ => (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))))
          (Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2)) :=
        (hContR.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
      calc (∫ t in Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2), H t)
          ≤ ∫ t in Set.Ioc ((d : ℝ) / 4) ((d : ℝ) ^ 2), (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) :=
            setIntegral_mono_on (hHInt _ _) hIntR measurableSet_Ioc hPt
        _ = ∫ t in ((d : ℝ) / 4)..((d : ℝ) ^ 2), (32 / t ^ 2) * Real.exp (-((d : ℝ) ^ 2 / (16 * t))) :=
            (intervalIntegral.integral_of_le hd4LeSq).symm
        _ = G ((d : ℝ) ^ 2) - G ((d : ℝ) / 4) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hGDeriv
              (hContR.intervalIntegrable_of_Icc hd4LeSq)
        _ ≤ G ((d : ℝ) ^ 2) := sub_le_self _ (by dsimp only [G]; positivity)
        _ ≤ 512 / (d : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity))
    -- Piece 2c: `∫_{d²}^{M²} H ≤ 6 / d²`
    have hP3 : (∫ t in Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2), H t) ≤ 6 / (d : ℝ) ^ 2 := by
      have hPt : ∀ t ∈ Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2), H t ≤ 6 / t ^ 2 := fun t ht => by
        have htPos : 0 < t := lt_trans (by positivity) ht.1
        have hInvM : 1 / (M : ℝ) ≤ 1 / Real.sqrt t :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr htPos) (Real.sqrt_le_iff.mpr ⟨hMP.le, ht.2⟩)
        have hEach : ∀ ν : Fin 4, torusHeat1D M t (x ν) ≤ 3 / (2 * Real.sqrt t) := fun ν => by
          have h1 := (torusHeat1D_le_zero M t (x ν)).trans (torusHeat1D_zero_le M htPos)
          linarith [show 1 / Real.sqrt t + 1 / (2 * Real.sqrt t) = 3 / (2 * Real.sqrt t) by ring]
        dsimp only [H]
        calc (∏ ν : Fin 4, torusHeat1D M t (x ν))
            ≤ ∏ _ν : Fin 4, (3 / (2 * Real.sqrt t)) :=
              Finset.prod_le_prod (fun ν _ => torusHeat1D_nonneg M htPos.le _) fun ν _ => hEach ν
          _ = (3 / (2 * Real.sqrt t)) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (81 / 16 : ℝ) / t ^ 2 := by
              rw [div_pow, mul_pow, show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring,
                Real.sq_sqrt htPos.le]; ring
          _ ≤ 6 / t ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
      have hContR : ContinuousOn (fun t : ℝ => 6 / t ^ 2) (Set.Icc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2)) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
          pow_ne_zero 2 (lt_of_lt_of_le (by positivity) ht.1).ne'
      have hDeriv : ∀ t ∈ Set.uIcc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2),
          HasDerivAt (fun x : ℝ => -6 * x⁻¹) (6 / t ^ 2) t := fun t ht => by
        rw [Set.uIcc_of_le hdSqLeM2] at ht
        have htPos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        exact ((hasDerivAt_inv htPos.ne').const_mul (-6 : ℝ)).congr_deriv (by ring)
      calc (∫ t in Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2), H t)
          ≤ ∫ t in Set.Ioc ((d : ℝ) ^ 2) ((M : ℝ) ^ 2), (6 / t ^ 2) :=
            setIntegral_mono_on (hHInt _ _) ((hContR.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
              measurableSet_Ioc hPt
        _ = ∫ t in ((d : ℝ) ^ 2)..((M : ℝ) ^ 2), (6 / t ^ 2) :=
            (intervalIntegral.integral_of_le hdSqLeM2).symm
        _ = (-6 * ((M : ℝ) ^ 2)⁻¹) - (-6 * ((d : ℝ) ^ 2)⁻¹) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hContR.intervalIntegrable_of_Icc hdSqLeM2)
        _ ≤ 6 / (d : ℝ) ^ 2 := by rw [div_eq_mul_inv]; linarith [show (0 : ℝ) ≤ 6 * ((M : ℝ) ^ 2)⁻¹ by positivity]
    have hSum903 : |torusGreen4D M x| ≤ 903 / (d : ℝ) ^ 2 := by
      rw [torusGreen4D_split M x]
      have hTri := abs_add_le
        (∫ t in Set.Ioc (0 : ℝ) ((M : ℝ) ^ 2), (H t - 1 / (M : ℝ) ^ 4))
        ((1 / (M : ℝ) ^ 4) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
          (Real.exp (-((M : ℝ) ^ 2) * lapEig M p) / lapEig M p) *
            Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * (x ν).val : ℕ) : ℝ) / (M : ℝ)))
      linarith [hTri, hTail, hSubInt, hSplit3, hP1, hP2, hP3,
        show (1 / (4 * (d : ℝ) ^ 2) + 1 / (4 * (d : ℝ) ^ 2) + 384 / (d : ℝ) ^ 2 + 512 / (d : ℝ) ^ 2 + 6 / (d : ℝ) ^ 2 : ℝ) =
          902.5 / (d : ℝ) ^ 2 by ring,
        show (902.5 : ℝ) / (d : ℝ) ^ 2 ≤ 903 / (d : ℝ) ^ 2 from div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)]
    have hSq1 : (d : ℝ) ^ 2 + 1 ≤ 2 * (d : ℝ) ^ 2 := by
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith
    calc |torusGreen4D M x| ≤ 903 / (d : ℝ) ^ 2 := hSum903
      _ = 1806 / (2 * (d : ℝ) ^ 2) := by ring
      _ ≤ 1806 / ((d : ℝ) ^ 2 + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hSq1

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
