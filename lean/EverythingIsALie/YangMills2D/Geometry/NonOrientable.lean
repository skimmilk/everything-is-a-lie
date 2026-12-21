/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.CrosscapBase
import EverythingIsALie.YangMills2D.Continuum.AbelianContinuumAndChernClass
import EverythingIsALie.YangMills2D.Geometry.SUNMigdalWittenInstance

/-!
# 2D Continuum Yang–Mills on Non-Orientable Surfaces for `SU(2)`, `U(1)`, and All-`N` `SU(N)`

Instantiates `YangMills2DCrosscapBase` on `SU(2)`, `U(1)`, and all-`N` `SU(N)` (`N ≥ 2`),
establishing exact partition functions on `ℝℙ²`, the Klein bottle `K`, and `N_k = #^k ℝℙ²`:

1. **`SU(2)` (`su2CrosscapYM2DSystem`):** `fsInd = (-1)^n`, `ℝℙ²`, `Z(N_{2g}, A) = Z(Σ_g, A)`
   (in particular `K = T²`), and zero-area limits for all `k ≥ 3` (`log 2` at `k = 3`,
   `∑' n, ((-1)^n)^k / (n + 1)^{k - 2}` for `k ≥ 4`, `π²/6` at `k = 4`, `π⁴/90` at `k = 6`).
2. **`U(1)` (`u1CrosscapYM2DSystem`):** `fsInd = δ_{n, 0}` and exact topological triviality
   `nonOrientableZ u1CrosscapYM2DSystem k A = 1` for all `k ≥ 1` and `A > 0`.
3. **All-`N` `SU(N)` (`suNCrosscapYM2DSystem N hN`):** `fsInd 0 = 1`, `fsInd fund = 0` and
   `fsInd adj = 1` for all `N ≥ 3` (including `SU(3)`), and `yang_mills_2d_non_orientable_master`.
-/

namespace EverythingIsALie.YangMills2D.NonOrientable
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.LatticeGauge.SU2Temporal EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 EverythingIsALie.YangMills2D.CompactGroup
open EverythingIsALie.YangMills2D.AbelianContinuum EverythingIsALie.YangMills2D.SUN
noncomputable section

/-! ### 1. Exact `SU(2)` Non-Orientable Yang–Mills (`su2CrosscapYM2DSystem`) and Zero-Area Limits -/

private lemma continuous_integral_compact_real {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {F : X × Y → ℝ} (hF : Continuous F) : Continuous (fun x : X => ∫ y : Y, F (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact continuous_of_dominated (bound := fun _ => M)
    (fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hM (x, y) (Set.mem_univ _))
    (integrable_const _) (Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const))

private lemma su2_haar_weyl_real_cc (f : CompactSU 2 → ℝ) (hc : Continuous f)
    (hcl : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂su2HaarMeasure = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 := by
  have hC := su2_haar_weyl_integration_zero_pi su2HaarMeasure (fun g => (f g : ℂ))
    (Complex.continuous_ofReal.comp hc) (fun g h => by simp [hcl])
  have h1 : ∫ g, (f g : ℂ) ∂su2HaarMeasure = ((∫ g, f g ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, (f (su2Torus θ) : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) =
      ((∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal
  rw [h1, h2, ← Complex.ofReal_mul] at hC; exact Complex.ofReal_injective hC

private lemma integral_cos_two_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((2 * (k : ℝ)) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have h2k : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => Real.sin ((2 * (k : ℝ)) * x) / (2 * (k : ℝ))) (Real.cos ((2 * (k : ℝ)) * θ)) θ := fun θ _ => by
      simpa [mul_div_cancel_right₀ _ h2k] using ((by simpa using (hasDerivAt_id θ).const_mul (2 * (k : ℝ)) :
        HasDerivAt (fun x : ℝ => (2 * (k : ℝ)) * x) (2 * (k : ℝ)) θ).sin).div_const (2 * (k : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hpi : Real.sin ((2 * (k : ℝ)) * Real.pi) = 0 := by
      rw [show (2 * (k : ℝ)) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]; exact Real.sin_int_mul_pi (2 * k)
    simp [hpi]

/-- **Exact `SU(2)` Frobenius–Schur Indicator:**
for every `n : ℕ` (spin `n/2`), `∫_{SU(2)} χ_n(U²) dμ(U) = (-1)^n`
(`+1` for integer/real spins `n = 2m`, `-1` for half-integer/pseudoreal spins `n = 2m + 1`). -/
theorem integral_su2CharOnGroup_sq (n : ℕ) :
    ∫ U : CompactSU 2, su2CharOnGroup n (U * U) ∂su2HaarMeasure = (-1 : ℝ) ^ n := by
  have hcont : Continuous (fun U : CompactSU 2 => su2CharOnGroup n (U * U)) :=
    (continuous_su2CharOnGroup n).comp (continuous_id.mul continuous_id)
  rw [su2_haar_weyl_real_cc _ hcont fun U V => by rw [show (V * U * V⁻¹) * (V * U * V⁻¹) = V * (U * U) * V⁻¹ by group, su2CharOnGroup_conj]]
  have htorus (θ : ℝ) : su2CharOnGroup n (su2Torus θ * su2Torus θ) =
      ∑ j : Fin (n + 1), Real.cos ((2 * ((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * θ) := by
    rw [← su2Torus_add, ← two_mul, su2CharOnGroup_torus, su2SpinCharReal, su2SpinGroupRep_char_torus, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (((n : ℤ) : ℂ) - 2 * ((j : ℤ) : ℂ)) * ((2 * θ : ℝ) : ℂ) * Complex.I =
      (((2 * (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have htrig (a : ℤ) (θ : ℝ) : Real.cos ((2 * (a : ℝ)) * θ) * Real.sin θ ^ 2 =
      (1 / 2 : ℝ) * Real.cos ((2 * (a : ℝ)) * θ) - (1 / 4 : ℝ) * Real.cos ((2 * ((a + 1 : ℤ) : ℝ)) * θ) -
        (1 / 4 : ℝ) * Real.cos ((2 * ((a - 1 : ℤ) : ℝ)) * θ) := by
    rw [show (2 * ((a + 1 : ℤ) : ℝ)) * θ = (2 * (a : ℝ)) * θ + 2 * θ by push_cast; ring,
      show (2 * ((a - 1 : ℤ) : ℝ)) * θ = (2 * (a : ℝ)) * θ - 2 * θ by push_cast; ring,
      Real.cos_add, Real.cos_sub, Real.cos_two_mul', Real.sin_sq]; ring
  have hrew : (fun θ : ℝ => su2CharOnGroup n (su2Torus θ * su2Torus θ) * Real.sin θ ^ 2) =
      fun θ => ∑ j : Fin (n + 1),
        ((1 / 2 : ℝ) * Real.cos ((2 * (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)) * θ) -
          (1 / 4 : ℝ) * Real.cos ((2 * ((((n : ℤ) - 2 * (j : ℤ)) + 1 : ℤ) : ℝ)) * θ) -
          (1 / 4 : ℝ) * Real.cos ((2 * ((((n : ℤ) - 2 * (j : ℤ)) - 1 : ℤ) : ℝ)) * θ)) :=
    funext fun θ => by rw [htorus θ, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => htrig _ θ
  rw [hrew, intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), Finset.mul_sum]
  have hterm (j : Fin (n + 1)) :
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        ((1 / 2 : ℝ) * Real.cos ((2 * (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)) * θ) -
          (1 / 4 : ℝ) * Real.cos ((2 * ((((n : ℤ) - 2 * (j : ℤ)) + 1 : ℤ) : ℝ)) * θ) -
          (1 / 4 : ℝ) * Real.cos ((2 * ((((n : ℤ) - 2 * (j : ℤ)) - 1 : ℤ) : ℝ)) * θ)) =
      (if (n : ℤ) - 2 * (j : ℤ) = 0 then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if (n : ℤ) - 2 * (j : ℤ) = -1 then 1 else 0) -
        (1 / 2 : ℝ) * (if (n : ℤ) - 2 * (j : ℤ) = 1 then 1 else 0) := by
    have hii (c : ℤ) : IntervalIntegrable (fun θ => Real.cos ((2 * (c : ℝ)) * θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub ((hii _).const_mul _ |>.sub ((hii _).const_mul _)) ((hii _).const_mul _),
      intervalIntegral.integral_sub ((hii _).const_mul _) ((hii _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_mul_int, integral_cos_two_mul_int, integral_cos_two_mul_int]
    have ha1 : ((n : ℤ) - 2 * (j : ℤ) + 1 = 0) ↔ ((n : ℤ) - 2 * (j : ℤ) = -1) := by omega
    have ha2 : ((n : ℤ) - 2 * (j : ℤ) - 1 = 0) ↔ ((n : ℤ) - 2 * (j : ℤ) = 1) := by omega
    simp only [ha1, ha2]; split_ifs <;> field_simp [Real.pi_ne_zero] <;> ring
  simp_rw [hterm]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsum : ∑ j : Fin (m + m + 1),
        ((if ((m + m : ℕ) : ℤ) - 2 * (j : ℤ) = 0 then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * (if ((m + m : ℕ) : ℤ) - 2 * (j : ℤ) = -1 then 1 else 0) -
          (1 / 2 : ℝ) * (if ((m + m : ℕ) : ℤ) - 2 * (j : ℤ) = 1 then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + m + 1))]
      · dsimp only; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · intro j _ hj; have : j.1 ≠ m := fun h => hj (Fin.ext h)
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, show m + m = 2 * m by omega, pow_mul]; norm_num
  · have h0 (j : Fin (2 * m + 1 + 1)) : ((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) ≠ 0 := by omega
    simp_rw [h0, ite_false, zero_sub]
    have hneg : ∑ j : Fin (2 * m + 1 + 1), (if ((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) = -1 then (1 : ℝ) else 0) = 1 :=
      (Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (2 * m + 1 + 1))
        (fun j _ hj => if_neg (by have : j.1 ≠ m + 1 := fun h => hj (Fin.ext h); omega))
        (fun h => (h (Finset.mem_univ _)).elim)).trans (by dsimp only; exact if_pos (by omega))
    have hpos : ∑ j : Fin (2 * m + 1 + 1), (if ((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) = 1 then (1 : ℝ) else 0) = 1 :=
      (Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m + 1 + 1))
        (fun j _ hj => if_neg (by have : j.1 ≠ m := fun h => hj (Fin.ext h); omega))
        (fun h => (h (Finset.mem_univ _)).elim)).trans (by dsimp only; exact if_pos (by omega))
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hneg, hpos, pow_succ, pow_mul]; norm_num

/-- **Exact `SU(2)` Single-Crosscap Gluing Identity:**
`∫_{SU(2)} χ_n(U² C) dμ(U) = ((-1)^n / (n + 1)) * χ_n(C)` for all `n : ℕ` and `C ∈ CompactSU 2`. -/
theorem integral_su2CharOnGroup_sq_mul (n : ℕ) (C : CompactSU 2) :
    ∫ U : CompactSU 2, su2CharOnGroup n (U * U * C) ∂su2HaarMeasure =
      (((-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * su2CharOnGroup n C := by
  let g : CompactSU 2 → ℝ := fun X => ∫ U : CompactSU 2, su2CharOnGroup n (U * U * X) ∂su2HaarMeasure
  let h : CompactSU 2 → ℝ := fun X => g X - (((-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * su2CharOnGroup n X
  suffices hh : ∀ X : CompactSU 2, h X = 0 by exact sub_eq_zero.mp (hh C)
  have hg_cont : Continuous g := continuous_integral_compact_real
    (F := fun p : CompactSU 2 × CompactSU 2 => su2CharOnGroup n (p.2 * p.2 * p.1))
    ((continuous_su2CharOnGroup n).comp ((continuous_snd.mul continuous_snd).mul continuous_fst))
  have hg_conj (X V : CompactSU 2) : g (V * X * V⁻¹) = g X := by
    dsimp only [g]
    rw [← integral_mul_left_eq_self (μ := su2HaarMeasure) (fun U => su2CharOnGroup n (U * U * (V * X * V⁻¹))) V,
      ← integral_mul_right_eq_self (μ := su2HaarMeasure) (fun U => su2CharOnGroup n ((V * U) * (V * U) * (V * X * V⁻¹))) V⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [show (V * (U * V⁻¹)) * (V * (U * V⁻¹)) * (V * X * V⁻¹) = V * (U * U * X) * V⁻¹ by group, su2CharOnGroup_conj]
  refine su2_classFn_eq_zero_of_orthogonal_chars (hg_cont.sub (continuous_const.mul (continuous_su2CharOnGroup n)))
    (fun X V => by simp only [h, hg_conj, su2CharOnGroup_conj]) fun m => ?_
  have hint_g : Integrable (fun X => g X * su2CharOnGroup m X) su2HaarMeasure :=
    (hg_cont.mul (continuous_su2CharOnGroup m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun X => ((((-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * su2CharOnGroup n X) * su2CharOnGroup m X) su2HaarMeasure :=
    ((continuous_const.mul (continuous_su2CharOnGroup n)).mul (continuous_su2CharOnGroup m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun X => h X * su2CharOnGroup m X) = fun X =>
      g X * su2CharOnGroup m X - ((((-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * su2CharOnGroup n X) * su2CharOnGroup m X from
      funext fun X => by simp only [h]; ring, integral_sub hint_g hint_c]
  have hterm1 : ∫ X, g X * su2CharOnGroup m X ∂su2HaarMeasure = if n = m then ((-1 : ℝ) ^ n) / ((n : ℝ) + 1) else 0 := by
    have hswap : ∫ X, (∫ U, su2CharOnGroup n (U * U * X) * su2CharOnGroup m X ∂su2HaarMeasure) ∂su2HaarMeasure =
        ∫ U, (∫ X, su2CharOnGroup n (U * U * X) * su2CharOnGroup m X ∂su2HaarMeasure) ∂su2HaarMeasure :=
      integral_integral_swap ((((continuous_su2CharOnGroup n).comp ((continuous_snd.mul continuous_snd).mul continuous_fst)).mul
        ((continuous_su2CharOnGroup m).comp continuous_fst)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [show ∀ X : CompactSU 2, g X * su2CharOnGroup m X =
        ∫ U, su2CharOnGroup n (U * U * X) * su2CharOnGroup m X ∂su2HaarMeasure from fun X => (integral_mul_const _ _).symm]
    rw [hswap]
    have heval (U : CompactSU 2) : ∫ X, su2CharOnGroup n (U * U * X) * su2CharOnGroup m X ∂su2HaarMeasure =
        if n = m then su2CharOnGroup n (U * U) / ((n : ℝ) + 1) else 0 := by
      rw [show (fun X : CompactSU 2 => su2CharOnGroup n (U * U * X) * su2CharOnGroup m X) =
          fun X => su2CharOnGroup n ((U * U) * X) * su2CharOnGroup m (X⁻¹ * 1) from
        funext fun X => by rw [mul_one, su2CharOnGroup_inv], integral_su2CharOnGroup_conv n m (U * U) 1]
      split_ifs with hnm; · subst hnm; simp
      · rfl
    simp_rw [heval]; by_cases hnm : n = m
    · simp only [hnm, ite_true, integral_div, integral_su2CharOnGroup_sq]
    · simp [hnm]
  have hterm2 : ∫ X, ((((-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * su2CharOnGroup n X) * su2CharOnGroup m X ∂su2HaarMeasure =
      if n = m then ((-1 : ℝ) ^ n) / ((n : ℝ) + 1) else 0 := by
    simp_rw [mul_assoc, integral_const_mul, integral_su2CharOnGroup_mul]; split_ifs <;> ring
  rw [hterm1, hterm2, sub_self]

/-- Concrete `CrosscapYM2DSystem (CompactSU 2) ℕ` instance for non-orientable 2D `SU(2)` Yang–Mills. -/
def su2CrosscapYM2DSystem : CrosscapYM2DSystem (CompactSU 2) ℕ where
  toCompactYM2DSystem := su2YM2DSystem
  char_sq_avg n C := by
    change ∫ U : CompactSU 2, (su2CharOnGroup n (U * U * C) : ℂ) ∂su2HaarMeasure =
      ((∫ U : CompactSU 2, (su2CharOnGroup n (U * U) : ℂ) ∂su2HaarMeasure) / ((n + 1 : ℕ) : ℂ)) * (su2CharOnGroup n C : ℂ)
    rw [integral_ofReal_su2, integral_ofReal_su2, integral_su2CharOnGroup_sq_mul, integral_su2CharOnGroup_sq]; push_cast; ring

theorem fsInd_su2 (n : ℕ) : fsInd su2CrosscapYM2DSystem n = (-1 : ℂ) ^ n := by
  change ∫ U : CompactSU 2, (su2CharOnGroup n (U * U) : ℂ) ∂su2HaarMeasure = _
  rw [integral_ofReal_su2, integral_su2CharOnGroup_sq]; push_cast; rfl

/-- Exact 2D `SU(2)` partition function on the real projective plane `ℝℙ²` (`k = 1`, `χ = 1`). -/
theorem hasSum_nonOrientableZ_su2_rp2 {A : ℝ} (hA : 0 < A) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * ((n : ℂ) + 1) * (Real.exp (-A * su2Casimir n) : ℂ))
      (nonOrientableZ su2CrosscapYM2DSystem 1 A) :=
  (hasSum_nonOrientableZ su2CrosscapYM2DSystem 1 hA).congr_fun fun n => by
    rw [fsInd_su2 n, pow_one]; simp only [su2CrosscapYM2DSystem, su2YM2DSystem, Nat.cast_add, Nat.cast_one]
    rw [show (2 - (1 : ℤ)) = 1 by norm_num, zpow_one]

/-- **Exact Even-Crosscap Equivalence for `SU(2)`:** `Z_{SU(2)}(N_{2g}, A) = Z_{SU(2)}(Σ_g, A)`. -/
theorem nonOrientableZ_su2_even_eq_migdalWittenZ (g : ℕ) {A : ℝ} (hA : 0 < A) :
    nonOrientableZ su2CrosscapYM2DSystem (2 * g) A = migdalWittenZ su2YM2DSystem g A := by
  refine (hasSum_nonOrientableZ su2CrosscapYM2DSystem (2 * g) hA).unique ((hasSum_migdalWittenZ su2YM2DSystem g hA).congr_fun fun n => ?_)
  rw [fsInd_su2 n, show ((-1 : ℂ) ^ n) ^ (2 * g) = (((-1 : ℂ) ^ 2) ^ (g * n)) by rw [← pow_mul, ← pow_mul]; congr 1; ring,
    show (((-1 : ℂ) ^ 2) ^ (g * n)) = 1 by norm_num, one_mul]; congr 2

/-- **Exact Klein-Bottle / Torus Equality for `SU(2)`:** `Z_{SU(2)}(K, A) = Z_{SU(2)}(T², A)`. -/
theorem nonOrientableZ_su2_klein_eq_torus {A : ℝ} (hA : 0 < A) :
    nonOrientableZ su2CrosscapYM2DSystem 2 A = migdalWittenZ su2YM2DSystem 1 A :=
  nonOrientableZ_su2_even_eq_migdalWittenZ 1 hA

/-- **Zero-Area Limit for Even-Crosscap `SU(2)` Surfaces (`k = 2g`, `g ≥ 2`):** `Z(N_{2g}, A) → wittenModuliVolume g`. -/
theorem tendsto_nonOrientableZ_su2_even_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem (2 * g) A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenModuliVolume g : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (tendsto_heatKernelPartition_zero_area hg)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  change (heatKernelPartition g A : ℂ) = _
  rw [nonOrientableZ_su2_even_eq_migdalWittenZ g hA, migdalWittenZ_su2_eq_heatKernelPartition g hA]

/-- **Zero-Area Limit for All `SU(2)` Non-Orientable Surfaces `N_k` (`k ≥ 4`, `χ = 2 - k ≤ -2`):**
`lim_{A → 0⁺} Z_{SU(2)}(N_k, A) = ∑' n, ((-1)^n)^k / (n + 1)^{k - 2}`. -/
theorem tendsto_nonOrientableZ_su2_zero_area {k : ℕ} (hk : 4 ≤ k) :
    Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem k A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, ((-1 : ℂ) ^ n) ^ k / ((n : ℂ) + 1) ^ (k - 2))) := by
  have hsum_bound : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (k - 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < k - 2)).comp_injective Nat.succ_injective).congr
      fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hzpow (n : ℕ) : ((n : ℂ) + 1) ^ (2 - (k : ℤ)) = 1 / ((n : ℂ) + 1) ^ (k - 2) := by
    rw [show (2 - (k : ℤ)) = -((k - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  let f : ℝ → ℕ → ℂ := fun A n =>
    ((-1 : ℂ) ^ n) ^ k * ((n : ℂ) + 1) ^ (2 - (k : ℤ)) * (Real.exp (-A * su2Casimir n) : ℂ)
  have hlim : Tendsto (fun A : ℝ => ∑' n : ℕ, f A n) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑' n : ℕ, ((-1 : ℂ) ^ n) ^ k / ((n : ℂ) + 1) ^ (k - 2))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n => ?_) ?_
    · have hcont : Continuous (fun A : ℝ => f A n) := by simp only [f]; fun_prop
      have h0 : f 0 n = ((-1 : ℂ) ^ n) ^ k / ((n : ℂ) + 1) ^ (k - 2) := by
        simp only [f, hzpow n, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one]; ring
      rw [← h0]; exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with A hA n
      simp only [f, hzpow n, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < A from hA, su2Casimir_nonneg n]))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  exact ((hasSum_nonOrientableZ su2CrosscapYM2DSystem k hA).congr_fun fun n => by
    rw [fsInd_su2 n]; simp only [f, su2CrosscapYM2DSystem, su2YM2DSystem, Nat.cast_add, Nat.cast_one]).tsum_eq

private lemma hasSum_paired_harmonic_log_two :
    HasSum (fun m : ℕ => 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2)) (Real.log 2) := by
  have hsum : Summable (fun m : ℕ => 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2)
      (fun m => by rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]; linarith)
      (fun m => by
        rw [show 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2) = 1 / (((2 * m : ℝ) + 1) * ((2 * m : ℝ) + 2)) by field_simp; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr fun m => by simp [Nat.cast_add, Nat.cast_one])
  rw [hsum.hasSum_iff_tendsto_nat]
  have hint_inv : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      fun x hx => by rw [Set.uIcc_of_le zero_le_one] at hx; dsimp only [Pi.add_apply, id_eq]; linarith [hx.1]).intervalIntegrable
  have hlog : ∫ x in (0 : ℝ)..1, (1 / (1 + x)) = Real.log 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simpa [one_div] using ((hasDerivAt_id x).const_add (1 : ℝ)).log (by linarith [hx.1] : 1 + x ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]; norm_num
  have hrem (N : ℕ) : Real.log 2 - ∑ m ∈ Finset.range N, (1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2)) =
      ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) := by
    have hterm (m : ℕ) : 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2) = ∫ x in (0 : ℝ)..1, (x ^ (2 * m) - x ^ (2 * m + 1)) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_pow, integral_pow]; norm_num [Nat.cast_add, Nat.cast_mul]; ring
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum (fun m _ => Continuous.intervalIntegrable (by fun_prop) 0 1),
      ← hlog, ← intervalIntegral.integral_sub hint_inv (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx; have hpos : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have htel : (1 + x) * ∑ m ∈ Finset.range N, (x ^ (2 * m) - x ^ (2 * m + 1)) = 1 - x ^ (2 * N) := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ, pow_succ]; ring
    field_simp [hpos]; linear_combination -htel
  have hrem_lim : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x)) atTop (nhds 0) := by
    refine squeeze_zero (fun N => intervalIntegral.integral_nonneg zero_le_one fun x hx => div_nonneg (pow_nonneg hx.1 _) (by linarith [hx.1]))
      (fun N => ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)))
    calc ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x)
        ≤ ∫ x in (0 : ℝ)..1, x ^ (2 * N) := intervalIntegral.integral_mono_on zero_le_one
            ((ContinuousOn.div (continuousOn_id.pow _) (continuousOn_const.add continuousOn_id)
              fun x hx => by rw [Set.uIcc_of_le zero_le_one] at hx; dsimp only [Pi.add_apply, id_eq]; linarith [hx.1]).intervalIntegrable)
            (Continuous.intervalIntegrable (by fun_prop) 0 1) (fun x hx => div_le_self (pow_nonneg hx.1 _) (by linarith [hx.1]))
      _ = 1 / ((2 * (N : ℝ)) + 1) := by rw [integral_pow]; norm_num
  simpa only [sub_zero] using ((tendsto_const_nhds (x := Real.log 2)).sub hrem_lim).congr fun N => by rw [← hrem N]; ring

/-- **Zero-Area Limit on `N_3` (`k = 3`, `χ = -1`, Witten's `log 2` Evaluation):**
`lim_{A → 0⁺} Z_{SU(2)}(N_3, A) = log 2`. -/
theorem tendsto_nonOrientableZ_su2_three_zero_area :
    Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem 3 A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2 : ℂ)) := by
  let b : ℝ → ℕ → ℝ := fun A m =>
    Real.exp (-A * su2Casimir (2 * m)) / ((2 * m : ℝ) + 1) -
      Real.exp (-A * su2Casimir (2 * m + 1)) / ((2 * m : ℝ) + 2)
  have hcas_le (m : ℕ) : su2Casimir (2 * m) ≤ su2Casimir (2 * m + 1) := by
    unfold su2Casimir; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_nn {A : ℝ} (hA : 0 < A) (m : ℕ) : 0 ≤ b A m := by
    dsimp only [b]; rw [sub_nonneg]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [hcas_le m])) (by positivity) (by linarith)
  have hbound_sum : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 1 / (m : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun m => by simp
  have hreal_lim : Tendsto (fun A : ℝ => ∑' m : ℕ, b A m) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
    rw [← hasSum_paired_harmonic_log_two.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun m => ?_) ?_
    · have hcont : Continuous (fun A : ℝ => b A m) := by simp only [b]; fun_prop
      have h0 : b 0 m = 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2) := by simp [b]
      rw [← h0]; exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with A hA m
      have hA_pos : 0 < A := hA
      rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn hA_pos m)]
      by_cases hm : m = 0
      · subst hm; simp only [ite_true, b, su2Casimir]; norm_num
        linarith [div_pos (Real.exp_pos (-(A * (3 / 4)))) two_pos]
      · rw [if_neg hm]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        have hcas_e : su2Casimir (2 * m) = (m : ℝ) * ((m : ℝ) + 1) := by unfold su2Casimir; push_cast; ring
        have hcas_o : su2Casimir (2 * m + 1) = (m : ℝ) * ((m : ℝ) + 1) + ((m : ℝ) + 3 / 4) := by unfold su2Casimir; push_cast; ring
        have hdecomp : b A m = Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) * (1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2)) +
            Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) * (1 - Real.exp (-A * ((m : ℝ) + 3 / 4))) / ((2 * m : ℝ) + 2) := by
          dsimp only [b]; rw [hcas_e, hcas_o, mul_add (-A), Real.exp_add]; ring
        have h1 : Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) * (1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2)) ≤ 1 / (4 * (m : ℝ) ^ 2) := by
          rw [show 1 / ((2 * m : ℝ) + 1) - 1 / ((2 * m : ℝ) + 2) = 1 / (((2 * m : ℝ) + 1) * ((2 * m : ℝ) + 2)) by field_simp; ring]
          have hnn : 0 ≤ A * ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
          exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans
            (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        have h2 : Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) * (1 - Real.exp (-A * ((m : ℝ) + 3 / 4))) / ((2 * m : ℝ) + 2) ≤
            1 / (2 * (m : ℝ) ^ 2) := by
          have hexp1 : 1 - Real.exp (-A * ((m : ℝ) + 3 / 4)) ≤ A * ((m : ℝ) + 3 / 4) := by linarith [Real.add_one_le_exp (-A * ((m : ℝ) + 3 / 4))]
          have hexp2 : Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) ≤ Real.exp (-A * (m : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hA_pos, hm1])
          have hA_exp : A * Real.exp (-A * (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) ^ 2 := by
            rw [le_div_iff₀ (by positivity), mul_comm (A * _), ← mul_assoc, show (m : ℝ) ^ 2 * A = A * (m : ℝ) ^ 2 by ring,
              show -A * (m : ℝ) ^ 2 = -(A * (m : ℝ) ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            linarith [Real.add_one_le_exp (A * (m : ℝ) ^ 2)]
          have hratio : ((m : ℝ) + 3 / 4) / ((2 * m : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc Real.exp (-A * ((m : ℝ) * ((m : ℝ) + 1))) * (1 - Real.exp (-A * ((m : ℝ) + 3 / 4))) / ((2 * m : ℝ) + 2)
              ≤ Real.exp (-A * (m : ℝ) ^ 2) * (A * ((m : ℝ) + 3 / 4)) / ((2 * m : ℝ) + 2) :=
                div_le_div_of_nonneg_right (mul_le_mul hexp2 hexp1 (by linarith [Real.exp_le_one_iff.mpr (show -A * ((m : ℝ) + 3 / 4) ≤ 0 by nlinarith)]) (Real.exp_pos _).le) (by positivity)
            _ = (A * Real.exp (-A * (m : ℝ) ^ 2)) * (((m : ℝ) + 3 / 4) / ((2 * m : ℝ) + 2)) := by ring
            _ ≤ (1 / (m : ℝ) ^ 2) * (1 / 2) := mul_le_mul hA_exp hratio (by positivity) (by positivity)
            _ = 1 / (2 * (m : ℝ) ^ 2) := by ring
        rw [hdecomp]
        have : 1 / (4 * (m : ℝ) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) ^ 2 := by
          rw [show 1 / (4 * (m : ℝ) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) = (3 / 4) * (1 / (m : ℝ) ^ 2) by ring]
          nlinarith [one_div_pos.mpr (show (0 : ℝ) < (m : ℝ) ^ 2 by positivity)]
        linarith
  refine ((Complex.continuous_ofReal.tendsto _).comp hreal_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  have hsumC : HasSum (fun n : ℕ => ((-1 : ℂ) ^ n) / ((n : ℂ) + 1) * (Real.exp (-A * su2Casimir n) : ℂ))
      (nonOrientableZ su2CrosscapYM2DSystem 3 A) :=
    (hasSum_nonOrientableZ su2CrosscapYM2DSystem 3 hA).congr_fun fun n => by
      rw [fsInd_su2 n, show ((-1 : ℂ) ^ n) ^ 3 = (-1 : ℂ) ^ n by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num]
      simp only [su2CrosscapYM2DSystem, su2YM2DSystem, Nat.cast_add, Nat.cast_one]
      rw [show (2 - ((3 : ℕ) : ℤ)) = (-1 : ℤ) by norm_num, zpow_neg_one]; ring
  have hlim_pair : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (b A m : ℂ)) atTop (nhds (nonOrientableZ su2CrosscapYM2DSystem 3 A)) := by
    refine (hsumC.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩ :
      Tendsto (fun N : ℕ => 2 * N) atTop atTop)).congr fun N => ?_
    induction N with
    | zero => simp
    | succ k ih =>
      dsimp only [Function.comp_apply] at ih ⊢
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      congr 1; have he : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [pow_succ, he]; simp only [b]; push_cast; ring
  have hsumC' : Summable (fun m : ℕ => (b A m : ℂ)) :=
    (Complex.ofRealCLM.hasSum (Summable.of_nonneg_of_le (hb_nn hA) (fun m => by
        have hle : b A m ≤ Real.exp (-A * su2Casimir (2 * m)) := by
          dsimp only [b]
          linarith [div_le_self (Real.exp_pos (-A * su2Casimir (2 * m))).le (by linarith : (1 : ℝ) ≤ (2 * m : ℝ) + 1),
            div_pos (Real.exp_pos (-A * su2Casimir (2 * m + 1))) (by positivity : (0 : ℝ) < (2 * m : ℝ) + 2)]
        exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le
          (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m)] : (1 : ℝ) ≤ (((2 * m : ℕ) : ℝ) + 1) ^ 2)))
      ((summable_sq_weight_heatKernel hA).comp_injective (fun _ _ h => by omega))).hasSum).summable
  change ((∑' m : ℕ, b A m : ℝ) : ℂ) = _
  rw [← (hsumC'.hasSum_iff_tendsto_nat.mpr hlim_pair).tsum_eq, Complex.ofReal_tsum]

/-! ### 2. Exact `U(1)` Non-Orientable Yang–Mills (`u1CrosscapYM2DSystem`) -/

/-- Exact `U(1)` crosscap character integral: `∫_{U(1)} U^{2n} dμ(U) = δ_{n, 0}`. -/
theorem integral_u1Haar_sq (n : ℤ) :
    ∫ U : U1Group, (U : ℂ) ^ (2 * n) ∂circleHaarMeasure = if n = 0 then (1 : ℂ) else 0 := by
  rw [integral_u1Haar_zpow (2 * n)]; simp [mul_eq_zero]

/-- Concrete `CrosscapYM2DSystem U1Group ℤ` instance for non-orientable 2D Abelian `U(1)` Yang–Mills. -/
def u1CrosscapYM2DSystem : CrosscapYM2DSystem U1Group ℤ where
  toCompactYM2DSystem := u1YM2DSystem
  char_sq_avg n C := by
    have hsq : (fun U : U1Group => ((U * U : U1Group) : ℂ) ^ n) = fun U : U1Group => (U : ℂ) ^ (2 * n) :=
      funext fun U => by rw [Circle.coe_mul, mul_zpow, ← zpow_add₀ (Circle.coe_ne_zero U), ← two_mul]
    have hrew : (fun U : U1Group => ((U * U * C : U1Group) : ℂ) ^ n) = fun U : U1Group => (U : ℂ) ^ (2 * n) * (C : ℂ) ^ n :=
      funext fun U => by rw [Circle.coe_mul, Circle.coe_mul, mul_zpow, mul_zpow, ← zpow_add₀ (Circle.coe_ne_zero U), ← two_mul]
    change ∫ U : U1Group, ((U * U * C : U1Group) : ℂ) ^ n ∂circleHaarMeasure =
      ((∫ U : U1Group, ((U * U : U1Group) : ℂ) ^ n ∂circleHaarMeasure) / ((1 : ℕ) : ℂ)) * (C : ℂ) ^ n
    rw [hrew, hsq, integral_mul_const]; simp

theorem fsInd_u1 (n : ℤ) : fsInd u1CrosscapYM2DSystem n = if n = 0 then (1 : ℂ) else 0 := by
  change ∫ U : U1Group, ((U * U : U1Group) : ℂ) ^ n ∂circleHaarMeasure = _
  rw [show (fun U : U1Group => ((U * U : U1Group) : ℂ) ^ n) = fun U : U1Group => (U : ℂ) ^ (2 * n) from
    funext fun U => by rw [Circle.coe_mul, mul_zpow, ← zpow_add₀ (Circle.coe_ne_zero U), ← two_mul], integral_u1Haar_sq]

/-- **Exact Topological Triviality of Non-Orientable 2D `U(1)` Yang–Mills:** `Z_{U(1)}(N_k, A) = 1` for all `k ≥ 1`, `A > 0`. -/
theorem nonOrientableZ_u1_eq_one {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 0 < A) :
    nonOrientableZ u1CrosscapYM2DSystem k A = 1 :=
  (hasSum_nonOrientableZ u1CrosscapYM2DSystem k hA).unique ((hasSum_ite_eq (0 : ℤ) (1 : ℂ)).congr_fun fun n => by
    rw [fsInd_u1 n]; by_cases hn : n = 0
    · subst hn; simp [u1CrosscapYM2DSystem, u1YM2DSystem]
    · simp [hn, zero_pow (by omega : k ≠ 0)])

/-! ### 3. All-`N` `SU(N)` Non-Orientable Yang–Mills (`suNCrosscapYM2DSystem`) and `SU(3)` Checks -/

/-- First-principles `CrosscapYM2DSystem (CompactSU N) (SUNDomPart N)` instance for every `N ≥ 2`. -/
def suNCrosscapYM2DSystem (N : ℕ) (hN : 2 ≤ N) : CrosscapYM2DSystem (CompactSU N) (SUNDomPart N) where
  toCompactYM2DSystem := suNYM2DSystem N hN
  char_sq_avg lam C := by
    have _ := suNIrrepSpace_nontrivial hN lam.val (lam.dom hN)
    exact compact_rep_char_sq_mul (suNHaarMeasure N) (suNGroupIrrep N hN lam.val (lam.dom hN))
      (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN)) (suNGroupIrrep_schur hN lam.val (lam.dom hN)) C

/-- Trivial representation Frobenius–Schur indicator on `SU(N)` (`N ≥ 2`) equals `1`. -/
theorem fsInd_suN_zero {N : ℕ} (hN : 2 ≤ N) : fsInd (suNCrosscapYM2DSystem N hN) 0 = 1 := by
  have hchar (U : CompactSU N) : (suNCrosscapYM2DSystem N hN).char 0 U = 1 := by
    change LinearMap.trace ℂ _ (suNGroupIrrep N hN 0 ((0 : SUNDomPart N).dom hN) U) = 1
    rw [← suNSchurClassFn_eq_irrep_char hN 0 ((0 : SUNDomPart N).dom hN) U]
    exact suNSchurClassFn_zero hN U
  rw [fsInd]; simp_rw [hchar]; exact suN_haar_integral_one N

/-- **Fundamental Quarks Decouple on Every Non-Orientable Surface (`N ≥ 3`):**
for every `N ≥ 3`, `fsInd (suNCrosscapYM2DSystem N _) (fundDomPart _) = 0` (by `ℤ_N` center shift
`U ↦ e^{2πi/N} U`), so the fundamental representation contributes zero to `Z_{SU(N)}(N_k, A)`. -/
theorem fsInd_suN_fund_eq_zero {N : ℕ} (hN : 3 ≤ N) :
    fsInd (suNCrosscapYM2DSystem N (by omega)) (fundDomPart (by omega)) = 0 := by
  have htr : fsInd (suNCrosscapYM2DSystem N (by omega)) (fundDomPart (by omega)) =
      ∫ U : CompactSU N, (U * U).1.trace ∂(suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => suNYM2DSystem_char_fund (by omega) (U * U))
  rw [htr]
  have hshift : ∫ U : CompactSU N, (U * U).1.trace ∂(suNHaarMeasure N) =
      (suNZeta N ^ 2) * ∫ U : CompactSU N, (U * U).1.trace ∂(suNHaarMeasure N) := by
    conv_lhs => rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun U => (U * U).1.trace) (suNCenterZeta N)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have hmul : ((suNCenterZeta N * U) * (suNCenterZeta N * U)).1 = (suNZeta N ^ 2) • (U * U).1 := by
      change ((suNCenterZeta N).1 * U.1) * ((suNCenterZeta N).1 * U.1) = (suNZeta N ^ 2) • (U.1 * U.1)
      rw [suNCenterZeta_val (by omega), Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
  have hne : suNZeta N ^ 2 ≠ 1 := fun h1 => by
    have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) ((suNZeta_pow_eq_one_iff (by omega) 2).mp h1); omega
  exact (mul_eq_zero.mp (by linear_combination -hshift : (suNZeta N ^ 2 - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- **Adjoint Representation is Real (`ν = +1`) for Every `SU(N)` (`N ≥ 3`):**
`fsInd (suNCrosscapYM2DSystem N _) (adjDomPart _) = 1` (in particular `+1` for `SU(3)` adjoint `8`). -/
theorem fsInd_suN_adj_eq_one {N : ℕ} (hN : 3 ≤ N) :
    fsInd (suNCrosscapYM2DSystem N (by omega)) (adjDomPart (by omega)) = 1 := by
  have hN2 : 2 ≤ N := by omega
  have htr_cont : Continuous (fun U : CompactSU N => U.1.trace) := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i).comp continuous_subtype_val)
  have htr2_cont : Continuous (fun U : CompactSU N => (U.1 * U.1).trace) := htr_cont.comp (continuous_id.mul continuous_id)
  have hadj_cont : Continuous (groupChar (suAdjGroupRep N)) := by
    rw [show groupChar (suAdjGroupRep N) = fun U => U.1.trace * star U.1.trace - 1 from funext fun U => char_suAdjGroupRep (by omega) U]
    exact (htr_cont.mul (continuous_star.comp htr_cont)).sub continuous_const
  have hshift_eq : (fun i : Fin N => adjPart N i + (N - 1 - i.1)) = suNAdjShift N := funext fun i => by
    unfold adjPart suNAdjShift; split_ifs <;> omega
  have hadj_eq : ∀ U : CompactSU N, (suNYM2DSystem N hN2).char (adjDomPart hN2) U = groupChar (suAdjGroupRep N) U := by
    let f : CompactSU N → ℂ := fun U => (suNYM2DSystem N hN2).char (adjDomPart hN2) U - groupChar (suAdjGroupRep N) U
    have hf_cont : Continuous f := ((suNYM2DSystem N hN2).char_cont (adjDomPart hN2)).sub hadj_cont
    have hf_conj (V U : CompactSU N) : f (V * U * V⁻¹) = f U := by simp only [f, (suNYM2DSystem N hN2).char_conj, groupChar_conj]
    have hf_torus_zero (θ : Fin (N - 1) → ℝ) : suNWeylDenom N θ * f (suNTorus N θ) = 0 := by
      simp only [f, mul_sub]
      have h1 : (suNYM2DSystem N hN2).char (adjDomPart hN2) (suNTorus N θ) = suNSchurClassFn N hN2 (adjPart N) (suNTorus N θ) :=
        (suNSchurClassFn_eq_irrep_char hN2 (adjPart N) ((adjDomPart hN2).dom hN2) _).symm
      rw [h1, suNWeylDenom_mul_suNSchurClassFn hN2 (adjPart N) θ, hshift_eq, (suN_concrete_groupChar_weylAlt hN θ).2.2.2.2.2, sub_self]
    have hnorm_int : ∫ U : CompactSU N, ((‖f U‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 0 := by
      rw [compactSUN_haar_weyl_integration hN2 (fun U => ((‖f U‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((continuous_norm.comp hf_cont).pow 2)) (fun V U => by simp [hf_conj])]
      have hzero : (fun θ : Fin (N - 1) → ℝ => ((‖f (suNTorus N θ)‖ ^ 2 : ℝ) : ℂ) * suNWeylDensity N θ) = fun _ => 0 :=
        funext fun θ => by
          unfold suNWeylDensity
          rw [← Complex.ofReal_mul, ← mul_pow, mul_comm ‖f (suNTorus N θ)‖, ← norm_mul, hf_torus_zero θ, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
      unfold suNWeylIntegral; rw [hzero, torusIntegral_zero_fun, mul_zero]
    have hof : ∫ U : CompactSU N, ((‖f U‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) =
        ((∫ U : CompactSU N, ‖f U‖ ^ 2 ∂(suNHaarMeasure N) : ℝ) : ℂ) := integral_ofReal
    have hreal_zero : ∫ U : CompactSU N, ‖f U‖ ^ 2 ∂(suNHaarMeasure N) = 0 :=
      Complex.ofReal_injective (by rw [← hof, hnorm_int, Complex.ofReal_zero])
    have hae : (fun U : CompactSU N => ‖f U‖ ^ 2) =ᵐ[suNHaarMeasure N] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (((continuous_norm.comp hf_cont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hreal_zero
    intro U
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (congrFun (Measure.eq_of_ae_eq hae ((continuous_norm.comp hf_cont).pow 2) continuous_const) U)))
  have hcont_c (idx : Fin 6) : Continuous (suNConcreteGroupChar N idx) := by
    fin_cases idx
    · exact (continuous_const (y := (1 : ℂ))).congr fun U => by simp [suNConcreteGroupChar, groupChar, suNTrivRep]
    · exact htr_cont.congr fun U => (char_suFundGroupRep N U).symm
    · exact (continuous_star.comp htr_cont).congr fun U => (char_suAntifundGroupRep N U).symm
    · exact (((htr_cont.pow 2).sub htr2_cont).div_const 2).congr fun U => (char_suAntisym2GroupRep N U).symm
    · exact (((htr_cont.pow 2).add htr2_cont).div_const 2).congr fun U => (char_suSym2GroupRep N U).symm
    · exact hadj_cont
  have hconj_c (idx : Fin 6) (V U : CompactSU N) : suNConcreteGroupChar N idx (V * U * V⁻¹) = suNConcreteGroupChar N idx U := by
    fin_cases idx <;> exact groupChar_conj _ V U
  have hinner_haar (i j : Fin 6) :
      ∫ U : CompactSU N, suNConcreteGroupChar N i U * star (suNConcreteGroupChar N j U) ∂(suNHaarMeasure N) =
        if suNConcreteShift N i = suNConcreteShift N j then 1 else 0 := by
    rw [compactSUN_haar_weyl_integration hN2 (fun U : CompactSU N => suNConcreteGroupChar N i U * star (suNConcreteGroupChar N j U))
      ((hcont_c i).mul (continuous_star.comp (hcont_c j))) (fun V U => by rw [hconj_c i, hconj_c j])]
    exact suN_concrete_groupChar_weylInner hN i j
  have hne34 : suNConcreteShift N 3 ≠ suNConcreteShift N 4 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩; simp [suNConcreteShift, suNAntisym2Shift, suNSym2Shift] at h0
  let p (i j : Fin 6) : CompactSU N → ℂ := fun U => suNConcreteGroupChar N i U * star (suNConcreteGroupChar N j U)
  have hint_prod (i j : Fin 6) : Integrable (p i j) (suNHaarMeasure N) :=
    ((hcont_c i).mul (continuous_star.comp (hcont_c j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfs_rew : fsInd (suNCrosscapYM2DSystem N hN2) (adjDomPart hN2) =
      ∫ U, ((((p 4 4 U - p 4 3 U) - p 3 4 U) + p 3 3 U) - (1 : ℂ)) ∂(suNHaarMeasure N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change (suNYM2DSystem N hN2).char (adjDomPart hN2) (U * U) = _
    rw [hadj_eq (U * U), char_suAdjGroupRep (by omega)]
    have hdiff : (U * U).1.trace = suNConcreteGroupChar N 4 U - suNConcreteGroupChar N 3 U := by
      change (U.1 * U.1).trace = groupChar (suSym2GroupRep N) U - groupChar (suAntisym2GroupRep N) U
      rw [char_suSym2GroupRep, char_suAntisym2GroupRep]; ring
    rw [hdiff, star_sub]; simp only [p]; ring
  rw [hfs_rew,
    show (∫ U, ((((p 4 4 U - p 4 3 U) - p 3 4 U) + p 3 3 U) - (1 : ℂ)) ∂suNHaarMeasure N) =
      (∫ U, (((p 4 4 U - p 4 3 U) - p 3 4 U) + p 3 3 U) ∂suNHaarMeasure N) - ∫ _, (1 : ℂ) ∂suNHaarMeasure N from
      integral_sub ((((hint_prod 4 4).sub (hint_prod 4 3)).sub (hint_prod 3 4)).add (hint_prod 3 3)) (integrable_const _),
    show (∫ U, (((p 4 4 U - p 4 3 U) - p 3 4 U) + p 3 3 U) ∂suNHaarMeasure N) =
      (∫ U, ((p 4 4 U - p 4 3 U) - p 3 4 U) ∂suNHaarMeasure N) + ∫ U, p 3 3 U ∂suNHaarMeasure N from
      integral_add (((hint_prod 4 4).sub (hint_prod 4 3)).sub (hint_prod 3 4)) (hint_prod 3 3),
    show (∫ U, ((p 4 4 U - p 4 3 U) - p 3 4 U) ∂suNHaarMeasure N) =
      (∫ U, (p 4 4 U - p 4 3 U) ∂suNHaarMeasure N) - ∫ U, p 3 4 U ∂suNHaarMeasure N from
      integral_sub ((hint_prod 4 4).sub (hint_prod 4 3)) (hint_prod 3 4),
    show (∫ U, (p 4 4 U - p 4 3 U) ∂suNHaarMeasure N) =
      (∫ U, p 4 4 U ∂suNHaarMeasure N) - ∫ U, p 4 3 U ∂suNHaarMeasure N from integral_sub (hint_prod 4 4) (hint_prod 4 3)]
  simp only [p, hinner_haar, suN_haar_integral_one N, ite_true, hne34, Ne.symm hne34, ite_false]; ring

/-- Concrete `SU(3)` non-orientable indicators: trivial `1` (`+1`), fundamental `3` (`0`), adjoint `8` (`+1`). -/
theorem su3_nonOrientable_indicators :
    let S₃ := suNCrosscapYM2DSystem 3 (by norm_num)
    fsInd S₃ 0 = 1 ∧ fsInd S₃ (fundDomPart (by norm_num)) = 0 ∧ fsInd S₃ (adjDomPart (by norm_num)) = 1 :=
  ⟨fsInd_suN_zero (by norm_num), fsInd_suN_fund_eq_zero (by norm_num), fsInd_suN_adj_eq_one (by norm_num)⟩

/-! ### 4. Master Summary Theorem -/

/-- **Master Theorem for 2D Continuum Yang–Mills on Non-Orientable Surfaces (`N_k = #^k ℝℙ²`):**
bundles exact `SU(2)` results (`fsInd = (-1)^n`, `ℝℙ²`, `K = T²`, Klein-bottle polygon relation,
zero-area limits for `k = 3` (`log 2`), `k = 4` (`π²/6`), `k = 6` (`π⁴/90`), and all `k ≥ 4`),
exact `U(1)` topological triviality (`Z = 1` for all `k ≥ 1`), and all-`N` `SU(N)` indicators
(trivial `= 1`, fundamental `= 0` and adjoint `= 1` for all `N ≥ 3`, including `SU(3)`). -/
theorem yang_mills_2d_non_orientable_master :
    (∀ (n : ℕ), fsInd su2CrosscapYM2DSystem n = (-1 : ℂ) ^ n) ∧
    (∀ (A : ℝ), 0 < A →
      HasSum (fun n : ℕ => (-1 : ℂ) ^ n * ((n : ℂ) + 1) * (Real.exp (-A * su2Casimir n) : ℂ))
        (nonOrientableZ su2CrosscapYM2DSystem 1 A) ∧
      nonOrientableZ su2CrosscapYM2DSystem 2 A = migdalWittenZ su2YM2DSystem 1 A ∧
      ∫ U : CompactSU 2, (∫ V : CompactSU 2, heatKernelG su2YM2DSystem A (U * V * U⁻¹ * V) ∂su2HaarMeasure) ∂su2HaarMeasure =
        nonOrientableZ su2CrosscapYM2DSystem 2 A) ∧
    (Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem 3 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2 : ℂ)) ∧
      Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem 4 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) ∧
      Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem 6 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi ^ 4 / 90 : ℝ) : ℂ)) ∧
      (∀ (k : ℕ), 4 ≤ k → Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem k A)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, ((-1 : ℂ) ^ n) ^ k / ((n : ℂ) + 1) ^ (k - 2))))) ∧
    (∀ (k : ℕ) (A : ℝ), 1 ≤ k → 0 < A → nonOrientableZ u1CrosscapYM2DSystem k A = 1) ∧
    (∀ (N : ℕ) (hN : 3 ≤ N),
      fsInd (suNCrosscapYM2DSystem N (by omega)) 0 = 1 ∧
      fsInd (suNCrosscapYM2DSystem N (by omega)) (fundDomPart (by omega)) = 0 ∧
      fsInd (suNCrosscapYM2DSystem N (by omega)) (adjDomPart (by omega)) = 1) :=
  ⟨fsInd_su2,
   fun A hA => ⟨hasSum_nonOrientableZ_su2_rp2 hA, nonOrientableZ_su2_klein_eq_torus hA,
     nonOrientableZ_klein_eq_commutator su2CrosscapYM2DSystem A⟩,
   ⟨tendsto_nonOrientableZ_su2_three_zero_area,
    by simpa [wittenModuliVolume_two] using tendsto_nonOrientableZ_su2_even_zero_area (g := 2) (le_refl 2),
    by simpa [wittenModuliVolume_three] using tendsto_nonOrientableZ_su2_even_zero_area (g := 3) (by omega),
    fun _ hk => tendsto_nonOrientableZ_su2_zero_area hk⟩,
   fun _ _ hk hA => nonOrientableZ_u1_eq_one hk hA,
   fun _ hN => ⟨fsInd_suN_zero (by omega), fsInd_suN_fund_eq_zero hN, fsInd_suN_adj_eq_one hN⟩⟩

end
end EverythingIsALie.YangMills2D.NonOrientable
